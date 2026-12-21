import CubicTwistCompletion

/-! Fixed additive twists for arbitrary interval weights of bounded variation. -/

noncomputable section
open Finset
namespace Chan.Cubic.Exchange
open Transition

lemma weight_le {M d : ℕ} (hd : d ∈ range M) :
    weight M d ≤ 4 / (1 + ((min d (M - d) : ℕ) : ℝ)) := by
  have hdm := mem_range.mp hd
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  by_cases h : d = 0
  · subst d
    rw [weight, ite_eq_left rfl]
    simp only [Nat.cast_zero, sub_zero, abs_zero, inv_zero, add_zero,
      abs_of_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M), min_eq_left (Nat.zero_le _)]
    have h' := one_div_le_one_div_of_le zero_lt_one h1
    rw [one_div (M : ℝ)] at h'
    linarith
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have hm : (0 : ℝ) < (M - d : ℕ) := Nat.cast_pos.mpr (by omega)
  let k := min d (M - d)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by unfold k; omega)
  have hk' := zero_lt_one.trans_le hk
  rw [weight, ite_eq_right h, zero_add, zero_sub, abs_neg, abs_of_pos hp,
    ← Nat.cast_sub hdm.le, abs_of_pos hm, ← one_div, ← one_div]
  refine (add_le_add (one_div_le_one_div_of_le hk' (Nat.cast_le.mpr (min_le_left _ _)))
    (one_div_le_one_div_of_le hk' (Nat.cast_le.mpr (min_le_right _ _)))).trans ?_
  change 1 / (k : ℝ) + 1 / (k : ℝ) ≤ 4 / (1 + (k : ℝ))
  rw [← add_div, div_le_div_iff₀ hk' (by positivity)]
  linarith

variable {M l r : ℕ} {x y B : ℝ}

theorem fixed_twist (hM : 1 ≤ M) (hs : ∀ i ∈ lattice x y, i < M)
    (ht : Ioc l r ⊆ lattice x y) (w : ℕ → ℂ)
    (hB : 0 ≤ B) (hv : l < r → variation w l r ≤ B) (ξ t : ℝ) :
    ‖∑ i ∈ Ioc l r, w i * exponential (ξ * t * Real.log i)‖ ≤
      ∑ d ∈ range M, B * weight M d * ‖twist ξ (freq M d) t x y‖ := by
  simpa only [twist, exp_add] using fourier_bound hM hs ht w
    (fun i => exponential (ξ * t * Real.log i)) hB hv

/-- The squared completion bound has one logarithmic loss and a common list of twists. -/
theorem fixed_twist_sq (hM : 1 ≤ M) (hs : ∀ i ∈ lattice x y, i < M)
    (ht : Ioc l r ⊆ lattice x y) (w : ℕ → ℂ)
    (hB : 0 ≤ B) (hv : l < r → variation w l r ≤ B) (ξ t : ℝ) :
    ‖∑ i ∈ Ioc l r, w i * exponential (ξ * t * Real.log i)‖ ^ 2 ≤
      B ^ 2 * (5 * (1 + Real.log M)) *
        ∑ d ∈ range M, weight M d * ‖twist ξ (freq M d) t x y‖ ^ 2 := by
  let a (d : ℕ) := ‖twist ξ (freq M d) t x y‖
  let z (d : ℕ) := Real.sqrt (weight M d)
  have hz (d : ℕ) : z d ^ 2 = weight M d := Real.sq_sqrt (weight_nonneg M d)
  have he (d : ℕ) : z d * (z d * a d) = weight M d * a d := by
    rw [← mul_assoc, ← sq, hz]
  have h := sum_mul_sq_le_sq_mul_sq (range M) z (fun d => z d * a d)
  simp only [he, mul_pow, hz] at h
  have hb := fixed_twist hM hs ht w hB hv ξ t
  simp only [mul_assoc B, ← mul_sum] at hb
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (weight_sum hM)
    (sum_nonneg fun d _ => mul_nonneg (weight_nonneg _ _) (sq_nonneg _)))) (sq_nonneg _)

end Chan.Cubic.Exchange
