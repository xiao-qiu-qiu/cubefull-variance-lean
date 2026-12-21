import CubicSpacing

/-!
# A quadratic estimate on a translated integer segment

For a set of phases in a half-unit interval, separation in terms of the
integer labels controls the off-diagonal part by a harmonic sum.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chan.Cubic
open Transition

private def dpKernel (N : ℕ) (ρ : ℝ) (i j : ℕ) : ℝ :=
  (if j = i then (N : ℝ) else 0) + ρ⁻¹ * |(i : ℝ) - j|⁻¹

private lemma dp_kernel_bound {ρ : ℝ} (hρ : 0 < ρ) {i j : ℕ} (a : ℝ) (N : ℕ)
    (ν : ℕ → ℝ) (hg : ρ * |(i : ℝ) - j| ≤ |ν i - ν j|) (hu : |ν i - ν j| ≤ 1 / 2) :
    ‖∑ n ∈ range N, exponential ((a + n) * (ν i - ν j))‖ ≤ dpKernel N ρ i j := by
  by_cases h : j = i
  · subst j
    unfold dpKernel
    rw [ite_eq_left rfl, sub_self (i : ℝ), abs_zero, inv_zero, mul_zero, add_zero]
    exact (norm_sum_le _ _).trans_eq (by simp only [exp_norm, sum_const, card_range,
      nsmul_eq_mul, mul_one])
  · have hd : 0 < |(i : ℝ) - j| :=
      abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm h)))
    have hp := mul_pos hρ hd
    refine (dir_geom (abs_pos.mp (hp.trans_le hg)) hu a N).trans ?_
    rw [dpKernel, ite_eq_right h, zero_add, ← mul_inv, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le hp hg

private lemma dp_row {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) {s : Finset ℕ}
    {i : ℕ} (hi : i ∈ s) :
    (∑ j ∈ s, dpKernel N ρ i j) ≤ N + ρ⁻¹ * (2 * (1 + Real.log s.card)) := by
  unfold dpKernel
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left hi, ← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (dir_gap_sum _ _) (by positivity))

private lemma dp_schur {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * dpKernel N ρ i j) ≤
      (N + ρ⁻¹ * (2 * (1 + Real.log s.card))) * ∑ i ∈ s, w i ^ 2 := by
  have hpair (i j : ℕ) : w i * w j * dpKernel N ρ i j ≤
      (w i ^ 2 * dpKernel N ρ i j + w j ^ 2 * dpKernel N ρ j i) / 2 := by
    have he : dpKernel N ρ j i = dpKernel N ρ i j := by
      unfold dpKernel
      rw [abs_sub_comm]
      simp only [eq_comm (a := i) (b := j)]
    have hk : 0 ≤ dpKernel N ρ i j := by unfold dpKernel; split <;> positivity
    rw [he, ← add_mul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (w i - w j)]) hk
  have hswap : (∑ i ∈ s, ∑ j ∈ s, w j ^ 2 * dpKernel N ρ j i) =
      ∑ i ∈ s, ∑ j ∈ s, w i ^ 2 * dpKernel N ρ i j := sum_comm
  refine (sum_le_sum (s := s) (fun i _ => sum_le_sum (s := s) (fun j _ => hpair i j))).trans ?_
  simp only [← sum_div, sum_add_distrib, hswap, add_self_div_two]
  rw [mul_comm _ (∑ i ∈ s, w i ^ 2), sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (dp_row hρ N hi) (sq_nonneg _)

private lemma dp_expand (s : Finset ℕ) (ν : ℕ → ℝ) (z : ℕ → ℂ) (a : ℝ) (N : ℕ) :
    (∑ n ∈ range N, ‖∑ i ∈ s, z i * exponential ((a + n) * ν i)‖ ^ 2) =
      ‖∑ i ∈ s, ∑ j ∈ s, (z i * conj (z j)) *
        ∑ n ∈ range N, exponential ((a + n) * (ν i - ν j))‖ := by
  have he (n : ℕ) :
      ((‖∑ i ∈ s, z i * exponential ((a + n) * ν i)‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, (z i * conj (z j)) *
          exponential ((a + n) * (ν i - ν j)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_sub, sub_eq_add_neg, exp_add, exp_neg]
    ring
  calc
    _ = ‖((∑ n ∈ range N, ‖∑ i ∈ s, z i * exponential ((a + n) * ν i)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ = _ := by
      rw [Complex.ofReal_sum]
      simp_rw [he]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm

/-- The translate a can be real. Only differences between the phases matter. -/
theorem dir_mean_square {s : Finset ℕ} {ν : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, ρ * |(i : ℝ) - j| ≤ |ν i - ν j|)
    (hspan : ∀ i ∈ s, ∀ j ∈ s, |ν i - ν j| ≤ 1 / 2)
    (z : ℕ → ℂ) (a : ℝ) (N : ℕ) :
    (∑ n ∈ range N, ‖∑ i ∈ s, z i * exponential ((a + n) * ν i)‖ ^ 2) ≤
      (N + ρ⁻¹ * (2 * (1 + Real.log s.card))) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  rw [dp_expand]
  refine le_trans ?_ (dp_schur hρ N s (fun i => ‖z i‖))
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left
    (dp_kernel_bound hρ a N ν (hsep i hi j hj) (hspan i hi j hj)) (by positivity)

/-- Arbitrary integer endpoints and phases in a translate of [-1/4,1/4]. -/
theorem separated_mean_square {s : Finset ℕ} {ν : ℕ → ℝ} {ρ β : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, ρ * |(i : ℝ) - j| ≤ |ν i - ν j|)
    (hbox : ∀ i ∈ s, |ν i - β| ≤ 1 / 4)
    (z : ℕ → ℂ) (a b : ℤ) :
    (∑ n ∈ Ico a b, ‖∑ i ∈ s, z i * exponential (n * ν i)‖ ^ 2) ≤
      (((Ico a b).card : ℝ) + ρ⁻¹ * (2 * (1 + Real.log s.card))) *
        ∑ i ∈ s, ‖z i‖ ^ 2 := by
  have hspan (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) : |ν i - ν j| ≤ 1 / 2 := by
    obtain ⟨hi₁, hi₂⟩ := abs_le.mp (hbox i hi)
    obtain ⟨hj₁, hj₂⟩ := abs_le.mp (hbox j hj)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Int.card_Ico, Int.Ico_eq_finset_map, sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
    Int.cast_add, Int.cast_natCast]
  exact dir_mean_square hρ hsep hspan z a _

end Chan.Cubic
