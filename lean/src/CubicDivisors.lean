import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Divisor bounds for product coefficients

We use the prime-power argument of TransDivisors. For each integer power
only the primes below a fixed threshold contribute constant factors.
-/

open Finset

namespace Chan.Cubic

private lemma prime_power_bound {k p : ℕ} (hk : 0 < k) (hp : p.Prime) (a : ℕ) :
    (a + 1) ^ k ≤ (if p < 2 ^ k then k ^ k else 1) * p ^ a := by
  by_cases h : p < 2 ^ k
  · rw [ite_eq_left h]
    have hblock : a + 1 ≤ k * (a / k + 1) := by
      have := Nat.mod_add_div a k
      have := Nat.mod_lt a hk
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hsmall : a + 1 ≤ k * 2 ^ (a / k) :=
      hblock.trans (Nat.mul_le_mul_left k (a / k).lt_two_pow_self)
    calc
      _ ≤ (k * 2 ^ (a / k)) ^ k := Nat.pow_le_pow_left hsmall k
      _ = k ^ k * 2 ^ (a / k * k) := by rw [mul_pow, pow_mul]
      _ ≤ k ^ k * p ^ a := Nat.mul_le_mul_left _ <|
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self a k)).trans
          (Nat.pow_le_pow_left hp.two_le a)
  · rw [ite_eq_right h, one_mul]
    calc
      _ ≤ (2 ^ a) ^ k := Nat.pow_le_pow_left a.lt_two_pow_self k
      _ = (2 ^ k) ^ a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a k]
      _ ≤ p ^ a := Nat.pow_le_pow_left (le_of_not_gt h) a

theorem divisor_power_bound (k : ℕ) (hk : 0 < k) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 0 < n → n.divisors.card ^ k ≤ B * n := by
  refine ⟨(k ^ k) ^ (2 ^ k), by positivity, ?_⟩
  intro n hn
  have hfac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  have hsub : n.primeFactors.filter (fun p => p < 2 ^ k) ⊆ range (2 ^ k) :=
    fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  have hcard := card_le_card hsub
  rw [card_range] at hcard
  rw [Nat.card_divisors hn.ne', ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors,
          (if p < 2 ^ k then k ^ k else 1) * p ^ n.factorization p :=
      prod_le_prod fun _ hp => prime_power_bound hk (Nat.prime_of_mem_primeFactors hp) _
    _ = (k ^ k) ^ (n.primeFactors.filter (fun p => p < 2 ^ k)).card * n := by
      rw [prod_mul_distrib, hfac,
        ← prod_filter (s := n.primeFactors) (fun p => p < 2 ^ k) (fun _ => k ^ k),
        prod_const]
    _ ≤ _ := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (pow_pos hk k) hcard)

/-- Uniform subpower bound for any fixed positive power of the divisor count. -/
theorem divisor_pow_le {δ : ℝ} (hδ : 0 < δ) {q : ℕ} (hq : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ^ q ≤ A * (n : ℝ) ^ δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk' : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hsmall : 1 / (k : ℝ) ≤ δ := by
    rw [div_le_iff₀ hk', mul_comm]
    exact ((div_lt_iff₀ hδ).mp hk).le
  obtain ⟨B, hB, h⟩ := divisor_power_bound (q * k) (mul_pos hq (Nat.cast_pos.mp hk'))
  refine ⟨(B : ℝ) ^ (1 / (k : ℝ)), by positivity, ?_⟩
  intro n hn
  have hpow : ((n.divisors.card : ℝ) ^ q) ^ k ≤ (B : ℝ) * n := by
    rw [← pow_mul]
    exact_mod_cast h n hn
  have hr := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / k)
  rw [← Real.rpow_natCast_mul (by positivity), mul_one_div, div_self hk'.ne',
    Real.rpow_one, Real.mul_rpow (by positivity) (by positivity)] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hsmall) (by positivity))

theorem divisor_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ A * (n : ℝ) ^ δ := by
  simpa only [pow_one] using divisor_pow_le hδ (by decide : 0 < 1)

end Chan.Cubic
