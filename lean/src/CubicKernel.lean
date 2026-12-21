import CubicPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Int.Interval

/-! # Finite triangular Fourier cutoff -/

noncomputable section
open Chan.Transition
open scoped Real ComplexConjugate
namespace Chan.Cubic.Osc

def freq (N : ℕ) := Finset.Icc (-(N : ℤ)) (N : ℤ)
def wt (N : ℕ) (k : ℤ) : ℝ := 1 - |(k : ℝ)| / N
def geom (N : ℕ) (x : ℝ) := ∑ j ∈ Finset.range N, exponential (j * x)
def ker (N : ℕ) (x : ℝ) : ℝ := ‖geom N x‖ ^ 2 / N

lemma ker_nonneg (N : ℕ) (x : ℝ) : 0 ≤ ker N x := by
  unfold ker
  positivity

lemma cont_exp : Continuous exponential := by
  unfold exponential
  fun_prop

lemma cont_ker (N : ℕ) : Continuous (ker N) := by
  unfold ker geom
  exact ((continuous_finsetSum _ (fun j _ => cont_exp.comp
    (continuous_const.mul continuous_id'))).norm.pow 2).div_const _

variable {N : ℕ} {k : ℤ}

lemma freq_abs (hk : k ∈ freq N) : |(k : ℝ)| ≤ N := by
  rw [freq, Finset.mem_Icc] at hk
  exact_mod_cast abs_le.mpr hk

lemma wt_mem (hN : 0 < N) (hk : k ∈ freq N) : wt N k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ((div_le_one (by positivity : (0 : ℝ) < N)).mpr (freq_abs hk)),
    sub_le_self _ (by positivity)⟩

private def dif (u : ℕ × ℕ) : ℤ := (u.1 : ℤ) - u.2

private lemma multiplicity (hk : k ∈ freq N) :
    (((Finset.range N ×ˢ Finset.range N).filter (fun u => dif u = k)).card : ℝ)
      = N - |(k : ℝ)| := by
  have he : ((Finset.range N ×ˢ Finset.range N).filter (fun u => dif u = k)).card =
      (Finset.Ico (max 0 k) (min N (k + N))).card := by
    refine Finset.card_bij (fun u _ => (u.1 : ℤ)) ?_ ?_ ?_
    · intro u hu
      obtain ⟨hu,hd⟩ := Finset.mem_filter.mp hu
      simp only [Finset.mem_product, Finset.mem_range] at hu
      unfold dif at hd
      rw [Finset.mem_Ico]
      omega
    · intro u hu v hv he
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      unfold dif at hu' hv'
      exact Prod.ext (by omega) (by omega)
    · intro i hi
      rw [Finset.mem_Ico] at hi
      refine ⟨(i.toNat, (i-k).toNat), ?_, by simp only; omega⟩
      apply Finset.mem_filter.mpr
      simp only [Finset.mem_product, Finset.mem_range, dif]
      omega
  rw [he, Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (by
    rw [freq, Finset.mem_Icc] at hk
    omega)]
  suffices min (N : ℤ) (k+N) - max 0 k = N - |k| by
    rw [this, Int.cast_sub, Int.cast_natCast, Int.cast_abs]
  rcases le_total 0 k with h | h
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_nonpos h]
    omega

lemma ker_fourier (hN : 0 < N) (x : ℝ) :
    (ker N x : ℂ) = ∑ k ∈ freq N, (wt N k : ℂ) * exponential (-(k : ℝ) * x) := by
  let e := fun k : ℤ => exponential (-(k : ℝ) * x)
  have hm : ∀ u ∈ Finset.range N ×ˢ Finset.range N, dif u ∈ freq N := by
    intro u hu
    simp only [Finset.mem_product, Finset.mem_range] at hu
    rw [dif, freq, Finset.mem_Icc]
    omega
  have hgeom : conj (geom N x) * geom N x =
      ∑ u ∈ Finset.range N ×ˢ Finset.range N, e (dif u) := by
    rw [Finset.sum_product, geom, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← exp_neg, ← exp_add]
    unfold e dif
    push_cast
    congr 1
    ring
  rw [ker, Complex.ofReal_div, Complex.ofReal_pow, ← Complex.conj_mul', hgeom,
    ← Finset.sum_fiberwise_of_maps_to' hm e, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← Complex.ofReal_natCast, multiplicity hk]
  change _ = (wt N k : ℂ) * e k
  unfold wt
  push_cast
  have h : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

private lemma chord {x : ℝ} (hx : |x| ≤ 1 / 2) : 2 * |x| ≤ ‖exponential x - 1‖ := by
  have h := Real.mul_abs_le_abs_sin (x := π * x) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at h
  rw [exponential, show 2 * (π : ℂ) * x * Complex.I =
    Complex.I * ((2 * π * x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * π * x / 2 = π * x by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg x]

private lemma geom_diff (N : ℕ) (x : ℝ) : ‖geom N x‖ * ‖exponential x - 1‖ ≤ 2 := by
  have he : geom N x * (exponential x - 1) =
      exponential (N * x) - exponential ((0 : ℕ) * x) := by
    rw [geom, Finset.sum_mul, ← Finset.sum_range_sub (fun j : ℕ => exponential (j * x))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, mul_one, ← exp_add, Nat.cast_succ, add_mul, one_mul]
  rw [← norm_mul, he]
  exact (norm_sub_le _ _).trans (by rw [Fresnel.phase_norm, Fresnel.phase_norm]; norm_num)

lemma ker_decay (N : ℕ) (x : ℝ) (n : ℤ) (hx : |x - n| ≤ 1 / 2) :
    |x - n| ^ 2 * ker N x ≤ 1 / N := by
  have h := chord hx
  rw [sub_eq_add_neg, exp_add, ← Int.cast_neg, exp_int, mul_one, Int.cast_neg,
    ← sub_eq_add_neg] at h
  have hg := (mul_le_mul_of_nonneg_left h (norm_nonneg (geom N x))).trans (geom_diff N x)
  have hu : |x - n| * ‖geom N x‖ ≤ 1 := by linarith
  rw [ker, ← mul_div_assoc, ← mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa using pow_le_pow_left₀ (by positivity) hu 2

end Chan.Cubic.Osc
