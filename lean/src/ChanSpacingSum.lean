import ChanDefs

/-!
# From a count of nearby frequencies to a weighted estimate

The dyadic cut is finite. The last term pays for every point outside it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Finset

namespace Chan.Spacing

private theorem step (z y : ℝ) (hy : 1 ≤ y) :
    (if z ≤ y * 2 then min 1 (1 / z) else (0:ℝ)) ≤
      (if z ≤ y then min 1 (1 / z) else 0) +
      (if z ≤ y * 2 then 1 / y else 0) := by
  have hy0 : 0 < y := by linarith
  by_cases h : z ≤ y
  · have hz : z ≤ y * 2 := by linarith
    simp only [ite_eq_left h, ite_eq_left hz]
    exact le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right h, zero_add]
    split
    · exact (min_le_right _ _).trans (one_div_le_one_div_of_le hy0 (le_of_not_ge h))
    · exact le_rfl

/-- Each dyadic annulus costs at most twice the linear counting constant. -/
private theorem partialBound {ι : Type} (s : Finset ι) (z : ι → ℝ) {C : ℝ}
    (h : ∀ u : ℝ, 1 ≤ u → ((s.filter fun i => z i ≤ u).card : ℝ) ≤ C * u)
    (k : ℕ) :
    (∑ i ∈ s, if z i ≤ (2:ℝ)^k then min 1 (1 / z i) else 0) ≤
      C * (1 + 2 * (k:ℝ)) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, add_zero, mul_one]
    calc
      _ ≤ ∑ i ∈ s, if z i ≤ 1 then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro i _
        split
        · exact min_le_left _ _
        · exact le_rfl
      _ ≤ C := by rw [sum_boole]; simpa using h 1 le_rfl
  | succ k ih =>
    have hy : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have hy0 : (0:ℝ) < 2^k := by positivity
    have hnext : (1:ℝ) ≤ 2^k * 2 := by linarith
    have layer : (∑ i ∈ s, if z i ≤ 2^k * 2 then (1:ℝ) / 2^k else 0) ≤ C * 2 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (h _ hnext) (by positivity : (0:ℝ) ≤ 1 / 2^k))
      exact le_of_eq (by field_simp)
    rw [pow_succ]
    calc
      _ ≤ ∑ i ∈ s, ((if z i ≤ 2^k then min 1 (1 / z i) else 0) +
            (if z i ≤ 2^k * 2 then (1:ℝ) / 2^k else 0)) :=
        sum_le_sum fun i _ => step _ _ hy
      _ ≤ C * (1 + 2 * (k:ℝ)) + C * 2 := by
        rw [sum_add_distrib]
        exact add_le_add ih layer
      _ = _ := by rw [Nat.cast_succ]; ring

theorem weightedBound {ι : Type} (s : Finset ι) (z : ι → ℝ) {C : ℝ}
    (h : ∀ u : ℝ, 1 ≤ u → ((s.filter fun i => z i ≤ u).card : ℝ) ≤ C * u)
    (k : ℕ) :
    (∑ i ∈ s, min 1 (1 / z i)) ≤ C * (1 + 2 * (k:ℝ)) + (s.card:ℝ) / 2^k := by
  calc
    _ ≤ ∑ i ∈ s, ((if z i ≤ (2:ℝ)^k then min 1 (1 / z i) else 0) + 1 / 2^k) := by
      apply sum_le_sum
      intro i _
      split
      · exact le_add_of_nonneg_right (by positivity)
      · rename_i hi
        rw [zero_add]
        exact (min_le_right _ _).trans
          (one_div_le_one_div_of_le (by positivity) (le_of_not_ge hi))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact add_le_add (partialBound s z h k) le_rfl

/-- A cutoff linear in the root parameter covers a polynomial-size set. -/
theorem rootBound {ι : Type} (s : Finset ι) (z : ι → ℝ) {R : ℝ}
    (hR : 2 ≤ R) (hsize : (s.card:ℝ) ≤ R^82)
    (h : ∀ u : ℝ, 1 ≤ u → ((s.filter fun i => z i ≤ u).card : ℝ) ≤ 4 * R^37 * u) :
    (∑ i ∈ s, min 1 (1 / z i)) ≤ 1320 * R^39 := by
  have hr : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  let k : ℕ := ⌈R⌉₊ * 82
  have hk : (k:ℝ) ≤ 164 * R := by
    dsimp only [k]
    push_cast
    linarith [Nat.ceil_lt_add_one hr0.le]
  have hpow : R^82 ≤ (2:ℝ)^k := by
    have hbase : R ≤ (2:ℝ)^⌈R⌉₊ := by
      apply (Nat.le_ceil R).trans
      exact_mod_cast (Nat.lt_two_pow_self (n := ⌈R⌉₊)).le
    rw [show k = ⌈R⌉₊ * 82 from rfl, pow_mul]
    exact pow_le_pow_left₀ hr0.le hbase _
  have htail : (s.card:ℝ) / 2^k ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < 2^k)).mpr (hsize.trans hpow)
  have hlevels : 1 + 2 * (k:ℝ) ≤ 329 * R := by linarith
  refine (weightedBound s z h k).trans ?_
  calc
    _ ≤ 4 * R^37 * (329 * R) + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hlevels (by positivity)) htail
    _ = 1316 * R^38 + 1 := by ring
    _ ≤ 1320 * R^39 := by
      linarith only [pow_le_pow_right₀ hr (by decide : 38 ≤ 39), one_le_pow₀ hr (n := 39)]

end Chan.Spacing
