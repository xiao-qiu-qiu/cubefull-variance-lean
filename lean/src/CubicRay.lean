import CubicCoordinate
import TransFresnelIntegral

/-! # One-sided stationary phase, including a saddle at an endpoint -/

noncomputable section
open Set Chan.Transition
open scoped Real
namespace Chan.Cubic.Osc

def half (c : ℝ) := (exponential (1/8) / (Real.sqrt c : ℂ)) / 2
def cost (K : ℝ) := 2*π*K + 5*K + 2*rate K
def bulk (K R lam L : ℝ) := cost K * (1 + Real.log R) / (lam*L)

lemma cost_pos {K : ℝ} (hk : 1 ≤ K) : 0 < cost K := by
  have := rate_pos hk
  unfold cost
  positivity

lemma half_tail {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ‖fres c r - half c‖ ≤ 1/(c*r) := by
  have hi := (quad_cont c).intervalIntegrable (μ := MeasureTheory.volume)
  have he : (∫ x in -r..0, quad c x) = fres c r := by
    have hh := intervalIntegral.integral_comp_neg (a := 0) (b := r) (quad c)
    simp only [neg_zero, quad, neg_sq] at hh
    exact hh.symm
  have ht := fresnel_integral_le hc hr
  rw [← intervalIntegral.integral_of_le (by linarith : -r ≤ r)] at ht
  change ‖(∫ x in -r..r, quad c x) - _‖ ≤ _ at ht
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-r) 0) (hi 0 r), he] at ht
  have h : (2:ℂ) * (fres c r - half c) =
      fres c r + fres c r - exponential (1/8) / (Real.sqrt c : ℂ) := by unfold half; ring
  change ‖fres c r + fres c r - _‖ ≤ _ at ht
  rw [← h, norm_mul] at ht
  rw [show ‖(2:ℂ)‖ = 2 by norm_num] at ht
  linarith [norm_nonneg (fres c r - half c)]

lemma fres_lip (c u v : ℝ) : ‖fres c u - fres c v‖ ≤ |u-v| := by
  have hi := (quad_cont c).intervalIntegrable (μ := MeasureTheory.volume)
  unfold fres
  rw [intervalIntegral.integral_interval_sub_left (hi 0 u) (hi 0 v)]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 1) (fun x _ => (Fresnel.phase_norm _).le)).trans_eq (one_mul _)

namespace Ray

variable {b L lam K R : ℝ} {f p q : ℝ → ℝ} (h : Ray b L lam K f p q)
include h

lemma inner (hw : width lam ≤ b) :
    ‖(∫ t in (0:ℝ)..width lam, exponential (f t)) - fres (q 0) (coord f (q 0) (width lam))‖ ≤
      2*π*K / (lam*L) + K / (lam*L) := by
  let s := width lam
  have hl := h.hlam
  have hL := h.hL
  have hk := h.hK
  have hs : 0 < s := width_pos hl
  have hc := h.c_pos
  have he : s^2 = 1/lam := by
    rw [eq_div_iff hl.ne', mul_comm]
    exact width_sq hl
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fres (q 0) s) _).trans (add_le_add ?_ ?_)
  · have hi := phase_int hs.le (f := f) (p := p) (fun t ht => h.deriv t ⟨ht.1,ht.2.trans hw⟩)
    have hj := (quad_cont (q 0)).intervalIntegrable (μ := MeasureTheory.volume) 0 s
    unfold fres
    rw [← intervalIntegral.integral_sub hi hj]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2*π * (K*lam/L*s^3)) ?_).trans_eq ?_
    · intro x hx
      rw [uIoc_of_le hs.le] at hx
      refine (Fresnel.phase_sub_le _ _).trans (mul_le_mul_of_nonneg_left
        ((h.taylor ⟨hx.1.le,hx.2.trans hw⟩).2.1.trans ?_) (by positivity))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2 3) (by positivity)
    rw [sub_zero, abs_of_pos hs, mul_assoc (2*π), mul_assoc (K*lam/L), ← pow_succ,
      show s^4 = (s^2)^2 by ring, he]
    field_simp
  refine (fres_lip _ _ _).trans ?_
  rw [abs_sub_comm, coord, div_sub' hc.ne', abs_div, abs_of_pos hc]
  have ht := (h.taylor (x := s) ⟨hs.le,hw⟩).2.2.1
  calc
    _ ≤ K*lam/L*s^2 / lam := div_le_div₀ (by positivity) ht hl h.c_bounds.1
    _ = _ := by rw [he]; field_simp

private lemma endpoint (hw : width lam ≤ b) :
    1 / radial f (q 0) b ≤ 2*K*(1+width lam) / (1+|p b|) := by
  have hl := h.hlam
  have hk := h.hK
  have hs := width_pos hl
  have hb := hs.trans_le hw
  have hr := h.radial_pos (right_mem_Icc.mpr h.hab) hb
  obtain ⟨hp,hp',_,_,hr',_⟩ := h.bounds (right_mem_Icc.mpr h.hab)
  have hb1 : 1/radial f (q 0) b ≤ width lam := by
    exact (one_div_le_one_div_of_le (mul_pos hl hs)
      ((mul_le_mul_of_nonneg_left hw hl.le).trans hr')).trans_eq (inv_width hl)
  have hb2 : p b / radial f (q 0) b ≤ K := by
    rw [div_le_iff₀ hr]
    exact hp'.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr' (by positivity))
  rw [abs_of_pos ((mul_pos hl hb).trans_le hp), le_div_iff₀ (by linarith [mul_pos hl hb]),
    mul_add, mul_one, div_mul_eq_mul_div, one_mul]
  nlinarith

lemma estimate (hR : 2 ≤ R) (hbR : b ≤ R) (hlR : lam ≤ R) :
    ‖(∫ t in (0:ℝ)..b, exponential (f t)) - half (q 0)‖ ≤
      2*K*(1+width lam) / (1+|p b|) + bulk K R lam L := by
  have hl := h.hlam
  have hk := h.hK
  have hL := h.hL
  have hs := width_pos hl
  have hc := h.c_pos
  have hr := rate_pos hk
  have hlog := Real.log_nonneg (by linarith : 1 ≤ R)
  by_cases hw : width lam ≤ b
  · have hb := hs.trans_le hw
    have hrad := h.radial_pos (right_mem_Icc.mpr h.hab) hb
    have ht := half_tail hc (div_pos hrad hc)
    rw [mul_div_cancel₀ _ hc.ne'] at ht
    have hlg : Real.log b - Real.log (width lam) ≤ 2 * Real.log R := by
      rw [← Real.log_div hb.ne' hs.ne', show 2 * Real.log R = Real.log (R^2) by
        rw [Real.log_pow]; norm_num]
      apply Real.log_le_log (div_pos hb hs)
      rw [width, one_div, div_inv_eq_mul, sq]
      exact mul_le_mul hbR ((Real.sqrt_le_left (by linarith : 0 ≤ R)).mpr
        (by nlinarith)) (by positivity) (by linarith)
    have hi := phase_int hs.le (f := f) (p := p)
      (fun t ht => h.deriv t ⟨ht.1,ht.2.trans hw⟩)
    have hj := phase_int hw (f := f) (p := p)
      (fun t ht => h.deriv t ⟨hs.le.trans ht.1,ht.2⟩)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fres (q 0) (coord f (q 0) b)) _).trans ?_
    rw [add_comm (2*K*(1+width lam) / (1+|p b|))]
    refine add_le_add ?_ (ht.trans (h.endpoint hw))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
    have hj' := h.outer hs hw
    have hz := h.inner hw
    have he (u v x y : ℂ) : u + v - x = (u-y) + (v-(x-y)) := by ring
    rw [he _ _ _ (fres (q 0) (coord f (q 0) (width lam)))]
    refine (norm_add_le ..).trans ((add_le_add hz hj').trans ?_)
    have hd : 0 < lam*L := by positivity
    refine (add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left hlg (div_nonneg hr.le hd.le)) le_rfl)).trans ?_
    unfold bulk cost
    rw [div_mul_eq_mul_div, ← add_div, ← add_div, ← add_div, div_le_div_iff_of_pos_right hd]
    nlinarith only [hr, mul_nonneg (by positivity : 0 ≤ 2*π*K+5*K) hlog]
  have ht : ‖half (q 0)‖ ≤ width lam := by
    rw [half, norm_div, norm_div, Fresnel.phase_norm, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [show ‖(2:ℂ)‖ = 2 by norm_num]
    exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hl) (Real.sqrt_le_sqrt h.c_bounds.1))
  have hb := h.hab
  obtain ⟨hp,hp',_⟩ := h.bounds (right_mem_Icc.mpr hb)
  have hp0 := (mul_nonneg hl.le hb).trans hp
  have hh := (norm_sub_le (∫ t in (0:ℝ)..b, exponential (f t)) (half (q 0))).trans
    (add_le_add (phase_trivial f hb) ht)
  have hcost := cost_pos hk
  refine hh.trans ((le_add_of_le_of_nonneg ?_ (by unfold bulk; positivity)))
  rw [abs_of_nonneg hp0, le_div_iff₀ (by positivity)]
  have hw' := le_of_not_ge hw
  have h1 : width lam * p b ≤ K := by
    calc
      _ ≤ width lam * (K*lam*width lam) :=
        mul_le_mul_of_nonneg_left (hp'.trans (mul_le_mul_of_nonneg_left hw'
          (by positivity))) hs.le
      _ = K := by linarith only [congrArg (K * ·) (width_sq hl)]
  nlinarith

end Ray
end Chan.Cubic.Osc
