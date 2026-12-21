import CubicSmallPairs

/-!
# Reassembling the finite Fourier second moment

The summation order agrees with the definition of the geometric input.
The zero-frequency contribution is restored from the one-period
sine expansion, including the exact length of the real interval.
-/

noncomputable section
open MeasureTheory Finset
open Chan.SmallFourier (amplitude diagonal_tail diagonal_sum wave)

namespace Chan.Cubic.SmallWindow

private lemma expand (M : ℕ) (S : Finset Base) (u : ℕ → Base → ℝ) :
    (∑ m ∈ Icc 1 M, ∑ i ∈ S, u m i) ^ 2 =
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, ∑ i ∈ S, ∑ j ∈ S, u m i * u n j := by
  rw [sq, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [sum_mul, mul_sum]

private lemma all_pairs (T H L : ℝ) (M : ℕ) (S : Finset Base) :
    mean T L (fun t => polynomial H M S t ^ 2) =
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, ∑ i ∈ S, ∑ j ∈ S, pair T L H m n i j := by
  have distribute {ι : Type} (s : Finset ι) (u : ι → ℝ → ℝ) (hu : ∀ i, Continuous (u i)) :
      mean T L (fun t => ∑ i ∈ s, u i t) = ∑ i ∈ s, mean T L (u i) :=
    mean_sum s u fun i _ => (hu i).integrableOn_Ioc
  unfold polynomial pair
  simp_rw [expand]
  unfold tone wave
  rw [distribute _ _ (by intro; fun_prop)]
  refine sum_congr rfl fun _ _ => ?_
  rw [distribute _ _ (by intro; fun_prop)]
  refine sum_congr rfl fun _ _ => ?_
  rw [distribute _ _ (by intro; fun_prop)]
  refine sum_congr rfl fun _ _ => ?_
  rw [distribute _ _ (by intro; fun_prop)]

private lemma all_main (H : ℝ) (M : ℕ) (S : Finset Base) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, ∑ i ∈ S, ∑ j ∈ S, main H m n i j) =
      truncated H M S := by
  unfold truncated
  apply sum_congr rfl
  intro m hm
  rw [sum_eq_single_of_mem m hm]
  · apply sum_congr rfl
    intro i hi
    rw [sum_eq_single_of_mem i hi]
    · simp [main]
    · intro j _ hj
      simp [main, Ne.symm hj]
  · intro n _ hn
    simp [main, Ne.symm hn]

private lemma add_bounds {ι : Type} {s : Finset ι} {u v w : ι → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, |u i - a * v i| ≤ 4 * w i + b * v i) :
    |(∑ i ∈ s, u i) - a * ∑ i ∈ s, v i| ≤ 4 * (∑ i ∈ s, w i) + b * ∑ i ∈ s, v i := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum h)

variable {T H L r : ℝ} {S : Finset Base} {M : ℕ}

lemma finite_bound (s : Scale T H S r) (hL : T ≤ L) (hu : L ≤ 2*T) (M : ℕ) :
    |mean T L (fun t => polynomial H M S t ^ 2) - (L-T)/T * truncated H M S| ≤
      4 * crossWeight T M S + maxBase T H / T * truncated H M S := by
  have hw : crossWeight T M S =
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, ∑ i ∈ S, ∑ j ∈ S,
        (1 / (m : ℝ)) * (1 / (n : ℝ)) * oscWeight T m n i j := by
    simp only [crossWeight, Finset.mul_sum]
  rw [all_pairs, ← all_main, hw]
  refine add_bounds fun m hm => add_bounds fun n hn => add_bounds fun i hi =>
    add_bounds fun j hj => ?_
  rw [← mul_assoc 4]
  exact pair_bound s hL hu (mem_Icc.mp hm).1 (mem_Icc.mp hn).1 hi hj

private lemma truncated_le (H : ℝ) (M : ℕ) (S : Finset Base) :
    truncated H M S ≤ S.card := by
  rw [truncated, sum_comm]
  calc
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      let z := H / base i
      refine (sum_le_hasSum _ (fun _ _ => by positivity) (diagonal_sum z)).trans ?_
      exact (mul_le_of_le_one_right (Int.fract_nonneg z)
        (sub_le_self _ (Int.fract_nonneg z))).trans (Int.fract_lt_one z).le
    _ = _ := by simp

private lemma truncated_error (hM : 1 ≤ M) (H : ℝ) (S : Finset Base) :
    |truncated H M S - ∑ i ∈ S, F (H / base i)| ≤ S.card * (2 / (M : ℝ)) := by
  rw [truncated, sum_comm, abs_sub_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, (2 / (M : ℝ)) := sum_le_sum fun i _ => diagonal_tail hM (H / base i)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private lemma scale_cost (s : Scale T H S r) :
    maxBase T H / T * truncated H (harmonics T H) S +
      S.card * (2 / (harmonics T H : ℝ)) ≤ 48/r := by
  have hr := s.hr
  have hm : 0 < (harmonics T H : ℝ) := Nat.cast_pos.mpr s.modes
  have hd : 0 ≤ truncated H (harmonics T H) S :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hcut : 2 / (harmonics T H : ℝ) ≤ 4 / r^15 := by
    rw [div_le_div_iff₀ hm (by positivity)]
    have h := (pow_le_pow_right₀ hr (by decide : 15 ≤ 128)).trans s.cutoff
    linarith only [h]
  refine (add_le_add (mul_le_mul s.width ((truncated_le ..).trans s.size) hd (by positivity))
    (mul_le_mul s.size hcut (by positivity) (by positivity))).trans_eq ?_
  field_simp
  ring

lemma polynomial_bound (s : Scale T H S r) (hL : T ≤ L) (hu : L ≤ 2*T) :
    |mean T L (fun t => polynomial H (harmonics T H) S t ^ 2) -
      (L-T)/T * ∑ i ∈ S, F (H / base i)| ≤
      4 * crossWeight T (harmonics T H) S + 48/r := by
  have hT := s.hT
  have he : |(L-T)/T * truncated H (harmonics T H) S -
      (L-T)/T * ∑ i ∈ S, F (H / base i)| ≤ S.card * (2 / (harmonics T H : ℝ)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hL) hT.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (length_le hT hu)).trans
      (truncated_error s.modes H S)
  refine (abs_sub_le _ _ _).trans ((add_le_add (finite_bound s hL hu _) he).trans ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (scale_cost s)

end Chan.Cubic.SmallWindow
