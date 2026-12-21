import CubicMomentDefs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A finite Gram inequality for complex exponential sums

Dualize the absolute values by choosing one phase in each row. Cauchy–Schwarz
on the coefficient index then leaves a quadratic form in the inner products
of the rows.
-/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chan.Cubic.Gram

/-- Local form of the weighted bound, with a window of diameter at most t⁴. -/
def Window (U : ℕ) (L K : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ (t : ℝ), 1 ≤ t → ∀ J ⊆ band U,
    (∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ t ^ 4) →
    ∀ w : ℕ → ℝ, (∀ i ∈ J, 0 ≤ w i) →
      (∑ i ∈ J, F i * w i) ≤
        K * (L * Real.sqrt (∑ i ∈ J, w i ^ 2) + t * ∑ i ∈ J, w i)

private lemma unit_phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  have hn := norm_ne_zero_iff.mpr hz
  refine ⟨conj z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self hn]
  · rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hn)]

private lemma expand_sq (J M : Finset ℕ) (D : ℕ → ℕ → ℂ) (u : ℕ → ℂ) :
    (∑ m ∈ M, ‖∑ i ∈ J, u i * D i m‖ ^ 2) =
      ‖∑ i ∈ J, ∑ j ∈ J, (u i * conj (u j)) * ∑ m ∈ M, D i m * conj (D j m)‖ := by
  have he (m : ℕ) :
      ((‖∑ i ∈ J, u i * D i m‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ J, ∑ j ∈ J, (u i * conj (u j)) * (D i m * conj (D j m)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  have hpos : 0 ≤ ∑ m ∈ M, ‖∑ i ∈ J, u i * D i m‖ ^ 2 := by positivity
  calc
    _ = ‖((∑ m ∈ M, ‖∑ i ∈ J, u i * D i m‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hpos]
    _ = _ := by
      rw [Complex.ofReal_sum]
      simp_rw [he]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm

/-- Dual Cauchy–Schwarz on a finite family of rows with arbitrary complex coefficients. -/
theorem matrix (J M : Finset ℕ) (D : ℕ → ℕ → ℂ) (z : ℕ → ℂ)
    (w : ℕ → ℝ) (hw : ∀ i ∈ J, 0 ≤ w i) :
    (∑ i ∈ J, ‖∑ m ∈ M, z m * D i m‖ * w i) ^ 2 ≤
      (∑ m ∈ M, ‖z m‖ ^ 2) *
        ∑ i ∈ J, ∑ j ∈ J, w i * w j * ‖∑ m ∈ M, D i m * conj (D j m)‖ := by
  let S (i : ℕ) := ∑ m ∈ M, z m * D i m
  choose v hv he using fun i => unit_phase (S i)
  let u (i : ℕ) := (w i : ℂ) * v i
  let T (m : ℕ) := ∑ i ∈ J, u i * D i m
  have hu (i : ℕ) (hi : i ∈ J) : ‖u i‖ = w i := by
    rw [show u i = (w i : ℂ) * v i from rfl, norm_mul, hv, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hw i hi)]
  have hsum : ((∑ i ∈ J, ‖S i‖ * w i : ℝ) : ℂ) = ∑ m ∈ M, z m * T m := by
    rw [Complex.ofReal_sum]
    simp only [T, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul, ← he i, mul_comm _ (w i : ℂ), ← mul_assoc]
    change u i * (∑ m ∈ M, z m * D i m) = _
    rw [mul_sum]
    exact sum_congr rfl fun m _ => by ring
  have hnorm : (∑ i ∈ J, ‖S i‖ * w i) ≤ ∑ m ∈ M, ‖z m‖ * ‖T m‖ := by
    have hpos := sum_nonneg (s := J) fun i hi => mul_nonneg (norm_nonneg (S i)) (hw i hi)
    have hh := norm_sum_le M (fun m => z m * T m)
    rw [← hsum, Complex.norm_real, Real.norm_of_nonneg hpos] at hh
    simpa only [norm_mul] using hh
  have ht : (∑ m ∈ M, ‖T m‖ ^ 2) ≤
      ∑ i ∈ J, ∑ j ∈ J, w i * w j * ‖∑ m ∈ M, D i m * conj (D j m)‖ := by
    unfold T
    rw [expand_sq]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, hu i hi, hu j hj]
  refine (pow_le_pow_left₀ (sum_nonneg fun i hi =>
    mul_nonneg (norm_nonneg _) (hw i hi)) hnorm 2).trans ?_
  exact (sum_mul_sq_le_sq_mul_sq M (fun m => ‖z m‖) (fun m => ‖T m‖)).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))

end Chan.Cubic.Gram
