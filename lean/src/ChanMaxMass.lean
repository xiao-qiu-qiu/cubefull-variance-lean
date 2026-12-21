import ChanMaxBlock
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The gcd sum for a dyadic decomposition

Joining adjacent intervals in the dyadic tree adds only nonnegative
cross terms to the sum of their masses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open MeasureTheory Finset
namespace Chan.Maximal

theorem mass_join {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    mass (Ioc a b) + mass (Ioc b c) ≤ mass (Ioc a c) := by
  unfold mass
  rw [← sum_Ioc_consecutive (fun n => ∑ m ∈ Ioc a c, (Nat.gcd n m : ℝ)) hab hbc]
  apply add_le_add
  · refine sum_le_sum fun n _ => sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
    exact fun m hm => mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2.trans hbc⟩
  · refine sum_le_sum fun n _ => sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
    exact fun m hm => mem_Ioc.mpr ⟨hab.trans_lt (mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2⟩

private def hit (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

private theorem hit_nonneg (d n : ℕ) : 0 ≤ hit d n := by
  unfold hit
  split <;> norm_num

private theorem hit_sum (d N : ℕ) :
    ∑ n ∈ Ioc 0 N, hit d n = ((N/d : ℕ) : ℝ) := by
  unfold hit
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_one]

private theorem gcd_majorant {N n : ℕ} (hn : n ∈ Ioc 0 N) (m : ℕ) :
    (Nat.gcd n m : ℝ) ≤ ∑ d ∈ Ioc 0 N, (d : ℝ) * hit d n * hit d m := by
  obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
  have hg : Nat.gcd n m ∈ Ioc 0 N := mem_Ioc.mpr ⟨Nat.gcd_pos_of_pos_left m hn0,
    (Nat.le_of_dvd hn0 (Nat.gcd_dvd_left n m)).trans hnN⟩
  have hs (d : ℕ) (_ : d ∈ Ioc 0 N) : 0 ≤ (d : ℝ) * hit d n * hit d m :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hit_nonneg _ _)) (hit_nonneg _ _)
  simpa only [hit, ite_eq_left (Nat.gcd_dvd_left n m), ite_eq_left (Nat.gcd_dvd_right n m), mul_one]
    using single_le_sum hs hg

private theorem divisor_bound (N : ℕ) :
    mass (Ioc 0 N) ≤ (N : ℝ)^2 * ∑ d ∈ Ioc 0 N, (1:ℝ) / d := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, (d : ℝ) * hit d n * hit d m :=
      sum_le_sum fun _ hn => sum_le_sum fun m _ => gcd_majorant hn m
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, (d : ℝ) * hit d n * ((N/d : ℕ) : ℝ) := by
      refine sum_congr rfl fun n _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← mul_sum, hit_sum]
    _ = ∑ d ∈ Ioc 0 N, (d : ℝ) * ((N/d : ℕ) : ℝ) * ((N/d : ℕ) : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_mul, ← mul_sum, hit_sum]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      have hpos : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      have hmul : ((N/d : ℕ) : ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hpos]
      calc
        _ = (((N/d : ℕ) : ℝ) * d)^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hmul 2

private theorem harmonic_dyadic (k : ℕ) :
    (∑ d ∈ Ioc 0 (2^k : ℕ), (1 : ℝ) / d) ≤ (k : ℝ)+1 := by
  induction k with
  | zero => norm_num [Nat.Ioc_succ_singleton]
  | succ k ih =>
    let b : ℕ := 2^k
    have hb : 0 < b := by dsimp [b]; positivity
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    have htail : (∑ d ∈ Ioc b (b+b), (1:ℝ)/d) ≤ 1 := by
      calc
        _ ≤ ∑ _d ∈ Ioc b (b+b), (1:ℝ)/b := by
          refine sum_le_sum fun d hd => one_div_le_one_div_of_le hbr ?_
          exact_mod_cast (mem_Ioc.mp hd).1.le
        _ = 1 := by
          rw [sum_const, Nat.card_Ioc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div,
              div_self hbr.ne']
    rw [pow_succ, Nat.mul_two, ← sum_Ioc_consecutive _ (Nat.zero_le b) (Nat.le_add_right b b)]
    rw [Nat.cast_succ]
    exact add_le_add ih htail

theorem mass_dyadic (k : ℕ) :
    mass (Ioc 0 (2^k : ℕ)) ≤ ((2^k : ℕ) : ℝ)^2 * ((k:ℝ)+1) :=
  (divisor_bound (2^k)).trans (mul_le_mul_of_nonneg_left (harmonic_dyadic k) (sq_nonneg _))

theorem dyadic_cover {N : ℕ} (hN : 1 ≤ N) :
    ∃ k : ℕ, N ≤ 2^k ∧ ((2^k : ℕ) : ℝ) ≤ 2 * N ∧
      (k : ℝ) + 1 ≤ 2 * (1 + Real.log (2 + (N : ℝ))) := by
  have hpow := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hr : (2 : ℝ)^Nat.log 2 N ≤ N := by exact_mod_cast hpow
  refine ⟨Nat.log 2 N + 1, (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le, ?_, ?_⟩
  · push_cast
    rw [pow_succ]
    linarith
  · have hlog : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (2 + (N : ℝ)) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (hr.trans (by linarith))
    have htwo : (1:ℝ)/2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))]

end Chan.Maximal
