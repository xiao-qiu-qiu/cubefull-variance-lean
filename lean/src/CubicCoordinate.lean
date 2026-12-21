import CubicCurve
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The change of variable and its oscillatory correction -/

noncomputable section
open Set Chan.Transition
namespace Chan.Cubic.Osc

def quad (c t : ℝ) := exponential (c*t^2/2)
def fres (c x : ℝ) := ∫ t in (0:ℝ)..x, quad c t
def remAmp (p f : ℝ → ℝ) (c x : ℝ) := (p x)⁻¹ - (radial f c x)⁻¹
def rate (K : ℝ) := K + 6*K^4

lemma quad_cont (c : ℝ) : Continuous (quad c) := by
  unfold quad exponential
  fun_prop

lemma rate_pos {K : ℝ} (hk : 1 ≤ K) : 0 < rate K := by unfold rate; positivity

private lemma cube_diff {t K : ℝ} (ht : 0 ≤ t) (htk : t ≤ K) (hk : 1 ≤ K) :
    |t^3-1| ≤ |t-1| * (3*K^2) := by
  rw [show t^3-1 = (t-1)*(t^2+t+1) by ring, abs_mul, abs_of_nonneg
    (by positivity : 0 ≤ t^2+t+1)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [pow_le_pow_left₀ ht htk 2]) (abs_nonneg _)

private lemma correction_bounds {u r c Q lam L x K : ℝ}
    (hl : 0 < lam) (hL : 1 ≤ L) (hK : 1 ≤ K) (hx : 0 < x)
    (hu : lam*x ≤ u) (hu' : u ≤ K*lam*x) (hr : lam*x ≤ r)
    (hc : 0 < c) (hc' : c ≤ K*lam)
    (hQ : |Q-c| ≤ K*lam/L*x) (he : |u-r| ≤ 2*(K*lam/L)*x^2) :
    |u⁻¹ - r⁻¹| ≤ 2*K / (lam*L) ∧
    |-Q / u^2 - (-(c*u/r) / r^2)| ≤ rate K / (lam*L) / x := by
  have hu0 := (mul_pos hl hx).trans_le hu
  have hr0 := (mul_pos hl hx).trans_le hr
  have hL0 : 0 < L := by linarith
  have hK0 : 0 < K := by linarith
  constructor
  · rw [show u⁻¹ - r⁻¹ = -(u-r)/(u*r) by field_simp; ring, abs_div, abs_neg, abs_of_pos
      (mul_pos hu0 hr0)]
    calc
      _ ≤ 2*(K*lam/L)*x^2 / (lam*x*(lam*x)) := by gcongr
      _ = _ := by field_simp
  have hratio : u/r ≤ K := (div_le_iff₀ hr0).mpr (hu'.trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr hK0.le))
  have hd : |u/r - 1| ≤ 2*K/L*x := by
    rw [div_sub_one hr0.ne', abs_div, abs_of_pos hr0]
    calc
      _ ≤ 2*(K*lam/L)*x^2 / (lam*x) := by gcongr
      _ = _ := by field_simp
  have hcub := (cube_diff (div_nonneg hu0.le hr0.le) hratio hK).trans
    (mul_le_mul_of_nonneg_right hd (by positivity))
  have hid : -Q / u^2 - (-(c*u/r) / r^2) = (-(Q-c) + c*((u/r)^3-1)) / u^2 := by
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos (sq_pos_of_pos hu0)]
  calc
    _ ≤ (K*lam/L*x + K*lam*(2*K/L*x*(3*K^2))) / (lam*x)^2 := by
      apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ (by positivity) hu 2)
      refine (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) ?_)
      rw [abs_mul, abs_of_pos hc]
      exact mul_le_mul hc' hcub (abs_nonneg _) (by positivity)
    _ = _ := by unfold rate; field_simp; ring

namespace Ray

variable {b L lam K x : ℝ} {f p q : ℝ → ℝ} (h : Ray b L lam K f p q)
include h

lemma radial_pos (hx : x ∈ Icc 0 b) (hx0 : 0 < x) : 0 < radial f (q 0) x :=
  (mul_pos h.hlam hx0).trans_le (h.bounds hx).2.2.2.2.1

lemma rem_le (hx : x ∈ Icc 0 b) (hx0 : 0 < x) :
    |remAmp p f (q 0) x| ≤ 2*K / (lam*L) ∧
    |-(q x) / (p x)^2 - (-(q 0*p x/radial f (q 0) x) / (radial f (q 0) x)^2)| ≤
      rate K / (lam*L) / x := by
  obtain ⟨hu,hu',_,_,hr,_⟩ := h.bounds hx
  obtain ⟨hQ,_,_,he⟩ := h.taylor hx
  exact correction_bounds h.hlam h.hL h.hK hx0 hu hu' hr h.c_pos h.c_bounds.2 hQ he

private lemma radial_deriv (hx : x ∈ Icc 0 b) (hx0 : 0 < x) :
    HasDerivAt (radial f (q 0)) (q 0 * p x / radial f (q 0) x) x := by
  have hr := h.radial_pos hx hx0
  have hv : 0 < 2 * q 0 * f x := Real.sqrt_pos.mp hr
  have hd := ((h.deriv x hx).const_mul (2 * q 0)).sqrt hv.ne'
  convert hd using 1
  · rfl
  change q 0 * p x / radial f (q 0) x = 2 * q 0 * p x / (2 * radial f (q 0) x)
  field_simp

private lemma fres_deriv (hx : x ∈ Icc 0 b) (hx0 : 0 < x) :
    HasDerivAt (fun t => fres (q 0) (coord f (q 0) t))
      (exponential (f x) * (↑(p x / radial f (q 0) x) : ℂ)) x := by
  have hr := h.radial_pos hx hx0
  have hc := h.c_pos
  have hd : HasDerivAt (coord f (q 0)) (p x / radial f (q 0) x) x := by
    convert (h.radial_deriv hx hx0).div_const (q 0) using 1
    · rfl
    field_simp
  have hv : quad (q 0) (coord f (q 0) x) = exponential (f x) := by
    unfold quad coord
    congr 1
    rw [div_pow, show radial f (q 0) x ^ 2 = 2 * q 0 * f x from
      Real.sq_sqrt (Real.sqrt_pos.mp hr).le]
    field_simp
  have hi := integral_deriv (quad_cont (q 0)) 0 (coord f (q 0) x)
  rw [hv] at hi
  simpa only [Complex.real_smul, mul_comm] using! hi.scomp x hd

lemma outer {s : ℝ} (hs : 0 < s) (hsb : s ≤ b) :
    ‖(∫ x in s..b, exponential (f x)) -
      (fres (q 0) (coord f (q 0) b) - fres (q 0) (coord f (q 0) s))‖ ≤
      rate K / (lam*L) * (Real.log b - Real.log s) + 4*K / (lam*L) := by
  let V (t : ℝ) := fres (q 0) (coord f (q 0) t)
  let B (t : ℝ) := rate K / (lam*L) * Real.log t
  have hi : Icc s b ⊆ Icc 0 b := Icc_subset_Icc hs.le le_rfl
  have ha := corrected hsb (fun x hx => h.deriv x (hi hx)) V (remAmp p f (q 0)) B (by
    intro x hx
    have hx0 := hs.trans_le hx.1
    have hu := (mul_pos h.hlam hx0).trans_le (h.bounds (hi hx)).1
    have hr := h.radial_pos (hi hx) hx0
    have hd : HasDerivAt B (rate K / (lam*L) / x) x := by
      convert (Real.hasDerivAt_log hx0.ne').const_mul (rate K / (lam*L)) using 1
      rw [div_eq_mul_inv _ x]
    refine ⟨_,_,_,h.fres_deriv (hi hx) hx0, ((h.deriv2 x (hi hx)).inv hu.ne').sub
      ((h.radial_deriv (hi hx) hx0).inv hr.ne'), hd, ?_, (h.rem_le (hi hx) hx0).2⟩
    unfold remAmp
    field_simp
    ring)
  refine ha.trans ?_
  unfold B
  rw [mul_sub, show 4*K / (lam*L) = 2*K / (lam*L) + 2*K / (lam*L) by ring]
  exact add_le_add le_rfl (add_le_add
    (h.rem_le (right_mem_Icc.mpr h.hab) (hs.trans_le hsb)).1 (h.rem_le ⟨hs.le,hsb⟩ hs).1)

end Ray
end Chan.Cubic.Osc
