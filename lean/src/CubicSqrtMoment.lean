import CubicSqrtWave
import CubicMeanSquare

/-!
# The fourth moment on the square root grid

At low frequencies use one factor from the first derivative test and three
trivial factors. At high frequencies use two factors from the second derivative
test and sum the other two by separation of the scaled square roots.
-/

noncomputable section
open Finset
namespace Chan.Cubic.SqrtSpacing

variable {M : ℝ} {N : ℕ}

private lemma short_log (hM : 1 ≤ M) (hN : (N : ℝ) ≤ 2 * M ^ 2) :
    1 + Real.log N ≤ 2 * (1 + Real.log M) := by
  rcases eq_or_ne N 0 with rfl | hn
  · rw [Nat.cast_zero, Real.log_zero]
    linarith [Real.log_nonneg hM]
  have hl := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hN
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  push_cast at hl
  linarith only [hl, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma separation (hM : 0 < M) (i : ℕ) (hi : i ∈ points M) (j : ℕ) (hj : j ∈ points M) :
    1 / (16 * M) * |(i : ℝ) - j| ≤ |coord M i - coord M j| := by
  have hsum : Real.sqrt i + Real.sqrt j ≤ 4 * Real.sqrt M := by
    linarith only [sqrt_upper hM (bounds hM hi).2, sqrt_upper hM (bounds hM hj).2]
  have hd : (i : ℝ) - j =
      (Real.sqrt i - Real.sqrt j) * (Real.sqrt i + Real.sqrt j) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  have hscale : 16 * M = 4 * Real.sqrt M * (4 * Real.sqrt M) := by
    rw [← sq, mul_pow, Real.sq_sqrt hM.le]
    ring
  rw [hd, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt i + Real.sqrt j)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))
    (by positivity : 0 ≤ 1 / (16 * M))).trans_eq ?_
  unfold coord
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.sqrt M), hscale]
  field_simp

private lemma span (hM : 0 < M) (i : ℕ) (hi : i ∈ points M) (j : ℕ) (hj : j ∈ points M) :
    |coord M i - coord M j| ≤ 1 / 2 := by
  have hr (n : ℕ) (hn : n ∈ points M) : coord M n ∈ Set.Icc 0 (1 / 2) := by
    unfold coord
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith only [sqrt_upper hM (bounds hM hn).2]
  obtain ⟨hil, hiu⟩ := hr i hi
  obtain ⟨hjl, hju⟩ := hr j hj
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma second_moment (hM : 1 ≤ M) (hN : (N : ℝ) ≤ 2 * (M * Real.sqrt M)) :
    (∑ k ∈ range N, ‖wave (points M) M k‖ ^ 2) ≤
      132 * (1 + Real.log M) * (M ^ 2 * Real.sqrt M) := by
  have hp := zero_lt_one.trans_le hM
  have hs := points_card hp
  have hlog := Real.log_nonneg hM
  have hbound := short_log hM (hs.trans (by nlinarith))
  have hm := le_mul_of_one_le_right hp.le (Real.one_le_sqrt.mpr hM)
  have hmean := dir_mean_square (ν := fun i => coord M i) (by positivity)
    (separation hp) (span hp) (fun _ => 1) 0 N
  simp only [zero_add, one_mul, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one,
    one_div, inv_inv] at hmean
  have hw : N + 16 * M * (2 * (1 + Real.log (points M).card)) ≤
      66 * (1 + Real.log M) * (M * Real.sqrt M) := by
    calc
      _ ≤ 2 * (M * Real.sqrt M) + 16 * (M * Real.sqrt M) * (2 * (2 * (1 + Real.log M))) := by
        exact add_le_add hN (mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num))
          (mul_le_mul_of_nonneg_left hbound (by norm_num)) (by positivity) (by positivity))
      _ ≤ _ := by
        linarith only [mul_nonneg hlog (by positivity : 0 ≤ M * Real.sqrt M)]
  exact hmean.trans ((mul_le_mul hw hs (by positivity) (by positivity)).trans_eq (by ring))

private lemma low_fourth (hM : 0 < M) {k : ℕ} (hk : (k : ℝ) ≤ M) :
    ‖wave (points M) M k‖ ^ 4 ≤ 256 * M ^ 4 * ((k : ℝ) + 1)⁻¹ := by
  have htr := trivial_bound hM k
  have hfirst : ‖wave (points M) M k‖ * k ≤ 16 * M := by
    rcases eq_or_ne k 0 with rfl | hn
    · rw [Nat.cast_zero, mul_zero]
      positivity
    have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact (le_div_iff₀ hp).mp (low hp hk)
  have hsmall : ‖wave (points M) M k‖ ≤ 32 * M / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hfirst, htr, hM]
  rw [pow_succ]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) htr 3) hsmall
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma pointwise (hM : 0 < M) (hN : (N : ℝ) ≤ 2 * (M * Real.sqrt M))
    (k : ℕ) (hk : k ∈ range N) :
    ‖wave (points M) M k‖ ^ 4 ≤ 256 * M ^ 4 * ((k : ℝ) + 1)⁻¹ +
      264 ^ 2 * (2 * (M * Real.sqrt M)) * ‖wave (points M) M k‖ ^ 2 := by
  rcases le_total (k : ℝ) M with h | h
  · exact (low_fourth hM h).trans (le_add_of_nonneg_right (by positivity))
  have hk' := (Nat.cast_le.mpr (mem_range.mp hk).le).trans hN
  have hb := pow_le_pow_left₀ (norm_nonneg _) (high hM h) 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hb
  have hu := hb.trans (mul_le_mul_of_nonneg_left hk' (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [show ‖wave (points M) M k‖ ^ 4 =
    ‖wave (points M) M k‖ ^ 2 * ‖wave (points M) M k‖ ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

/-- The fourth moment before division by the number of grid points. -/
theorem fourth_moment (hM : 1 ≤ M) (hN : (N : ℝ) ≤ 2 * (M * Real.sqrt M)) :
    (∑ k ∈ range N, ‖wave (points M) M k‖ ^ 4) ≤
      (512 + 264 ^ 3) * (1 + Real.log M) * M ^ 4 := by
  have hp := zero_lt_one.trans_le hM
  have hN' : (N : ℝ) ≤ 2 * M ^ 2 := by
    rw [sq]
    exact hN.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_self_iff.mpr (Or.inr hM)) hp.le) (by norm_num))
  have hh := (harmonic_le_one_add_log N).trans (short_log hM hN')
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Nat.cast_add, Nat.cast_one] at hh
  refine (sum_le_sum (pointwise hp hN)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
    (mul_le_mul_of_nonneg_left (second_moment hM hN) (by positivity))).trans_eq ?_
  calc
    _ = 512 * (1 + Real.log M) * M ^ 4 +
         264 ^ 3 * (1 + Real.log M) * M ^ 3 * Real.sqrt M ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hp.le]; ring

end Chan.Cubic.SqrtSpacing
