import CubicSmallPairs

/-!
# Removing the Fourier cutoff on the actual interval

The integral of a squared residual costs at most one extra period, for
any initial phase. A quadratic inequality transfers this bound to the
second moment using only the elementary uniform bound on the actual sum.
-/

noncomputable section
open MeasureTheory Finset Filter
open Chan.SmallFourier (resid periodic_resid resid_sq_int resid_sq_mean poly_shift)

namespace Chan.Cubic.SmallWindow

variable {T H L r : ℝ} {S : Finset Base} {M : ℕ}

private lemma whole_periods (hM : 1 ≤ M) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, resid M x ^ 2) ≤ (b-a+1) * (1 / (M : ℝ)) := by
  let f (x : ℝ) := resid M x ^ 2
  have hp : Function.Periodic f 1 := fun x => by simp only [f, periodic_resid M x]
  have hi (x y : ℝ) : IntervalIntegrable f volume x y :=
    resid_sq_int (g := fun t => t) continuous_id M x y
  let n := ⌈b-a⌉
  have hn : b - a ≤ (n : ℝ) := Int.le_ceil _
  have hn' : (n : ℝ) < b - a + 1 := Int.ceil_lt_add_one _
  have hx : b ≤ a + n • (1 : ℝ) := by rw [zsmul_eq_mul, mul_one]; linarith
  have hpos : ∀ x, 0 ≤ f x := fun _ => sq_nonneg _
  refine (intervalIntegral.integral_mono_interval le_rfl hab hx
    (Eventually.of_forall hpos) (hi a _)).trans ?_
  rw [hp.intervalIntegral_add_zsmul_eq n a hi, hp.intervalIntegral_add_eq a 0,
    zero_add, zsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (resid_sq_mean hM) (by linarith : (0 : ℝ) ≤ n)).trans
    (mul_le_mul_of_nonneg_right hn'.le (by positivity))

private lemma endpoint (hT : 0 < T) (hL : T ≤ L) (hu : L ≤ 2*T)
    (hM : 1 ≤ M) {p : ℝ} (hp : 0 < p) (hpT : p ≤ 8*T) (d : ℝ) :
    mean T L (fun t => resid M (t/p+d) ^ 2) ≤ 9 / (M : ℝ) := by
  have hab : T/p+d ≤ L/p+d := by gcongr
  have hlen : p*(L/p+d - (T/p+d) + 1) ≤ 9*T := by
    rw [add_sub_add_right_eq_sub, mul_add, mul_sub, mul_div_cancel₀ _ hp.ne',
      mul_div_cancel₀ _ hp.ne', mul_one]
    linarith
  rw [mean, ← intervalIntegral.integral_of_le hL, intervalIntegral.integral_comp_div_add
    (fun x => resid M x ^ 2) hp.ne', smul_eq_mul, div_le_iff₀ hT]
  refine (mul_le_mul_of_nonneg_left (whole_periods hM hab) hp.le).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ 1 / (M : ℝ))).trans_eq (by ring)

private def row (M : ℕ) (H : ℝ) (i : Base) (t : ℝ) : ℝ :=
  2 * resid M (t/base i + H/base i) ^ 2 + 2 * resid M (t/base i + 0) ^ 2

private lemma endpoint_int (M : ℕ) (T L p d : ℝ) :
    IntegrableOn (fun t => resid M (t/p+d) ^ 2) (Set.Ioc T L) :=
  (resid_sq_int (g := fun t => t/p+d) (by fun_prop) M T L).1

private lemma row_int (M : ℕ) (T H L : ℝ) (i : Base) :
    IntegrableOn (row M H i) (Set.Ioc T L) :=
  ((endpoint_int M T L (base i) (H/base i)).const_mul 2).add
    ((endpoint_int M T L (base i) 0).const_mul 2)

private lemma row_mean (s : Scale T H S r) (hL : T ≤ L) (hu : L ≤ 2*T)
    {i : Base} (hi : i ∈ S) :
    mean T L (row (harmonics T H) H i) ≤ 36 / (harmonics T H : ℝ) := by
  have hp := base_pos (s.support i hi).1
  have h := endpoint s.hT hL hu s.modes hp (s.period_bound hi)
  unfold row
  rw [mean_add ((endpoint_int _ _ _ _ _).const_mul _) ((endpoint_int _ _ _ _ _).const_mul _),
    mean_scale, mean_scale]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h (H/base i)) (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (h 0) (by norm_num : (0 : ℝ) ≤ 2))).trans_eq (by ring)

private lemma error_expansion (H : ℝ) (M : ℕ) (S : Finset Base) (t : ℝ) :
    part H S t - polynomial H M S t =
      ∑ i ∈ S, (resid M (t/base i + H/base i) - resid M (t/base i)) := by
  rw [polynomial, sum_comm, part, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold tone diff resid
  rw [← poly_shift, ← add_div]
  ring

private lemma error_square (H : ℝ) (M : ℕ) (S : Finset Base) (t : ℝ) :
    (part H S t - polynomial H M S t)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, row M H i t := by
  let f (i : Base) := resid M (t/base i + H/base i) - resid M (t/base i)
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  rw [error_expansion]
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
  intro i _
  simp only [f, row, add_zero]
  nlinarith only [sq_nonneg (resid M (t/base i + H/base i) + resid M (t/base i))]

private lemma change_square (x y : ℝ) {u : ℝ} (hu : 0 < u) :
    |x^2-y^2| ≤ 1/u * x^2 + (u+1) * (x-y)^2 := by
  rw [abs_le]
  constructor
  · field_simp
    nlinarith only [sq_nonneg (u*(x-y) + x), sq_nonneg (u*(x-y) - x)]
  · field_simp
    nlinarith only [sq_nonneg (u*(x-y) - x), mul_nonneg hu.le (sq_nonneg (x-y))]

private lemma error_cost (s : Scale T H S r) :
    1/r^32 * ((S.card : ℝ)*2)^2 +
      ((r^32+1)*S.card) * (S.card * (36 / (harmonics T H : ℝ))) ≤ 2368/r := by
  have hr := s.hr
  have hn := s.size
  have hm : 0 < (harmonics T H : ℝ) := Nat.cast_pos.mpr s.modes
  have hu : r^32+1 ≤ 2*r^32 := by linarith only [one_le_pow₀ hr (n := 32)]
  have hc : 36 / (harmonics T H : ℝ) ≤ 72 / r^64 := by
    rw [div_le_div_iff₀ hm (by positivity)]
    linarith only [(pow_le_pow_right₀ hr (by decide : 64 ≤ 128)).trans s.cutoff]
  calc
    _ ≤ 1/r^32 * (4*r^14*2)^2 +
        ((2*r^32)*(4*r^14)) * ((4*r^14) * (72/r^64)) := by gcongr
    _ = 2368/r^4 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by simpa using pow_le_pow_right₀ hr (by decide : 1 ≤ 4))

lemma transfer (s : Scale T H S r) (hL : T ≤ L) (hu : L ≤ 2*T) :
    |mean T L (fun t => part H S t ^ 2) -
      mean T L (fun t => polynomial H (harmonics T H) S t ^ 2)| ≤ 2368/r := by
  let M := harmonics T H
  let A := 1/r^32 * ((S.card : ℝ)*2)^2
  let B := (r^32+1) * (S.card : ℝ)
  have hr := s.hr
  have ha := (Regular.const A).on_Ioc T L
  have hb : IntegrableOn (fun t => ∑ i ∈ S, row M H i t) (Set.Ioc T L) :=
    integrable_finsetSum S (f := row M H) fun i _ => row_int M T H L i
  have hB : 0 ≤ B := by unfold B; positivity
  rw [← mean_sub ((regular_part H S).square.on_Ioc ..)
    ((regular_polynomial H M S).square.on_Ioc ..)]
  refine (mean_bound (g := fun t => A + B * ∑ i ∈ S, row M H i t)
    s.hT (ha.add (hb.const_mul B)) ?_).trans ?_
  · intro t
    refine (change_square _ _ (by positivity : 0 < r^32)).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left
        (by simpa only [sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (part_abs H S t) 2) (by positivity)
    · change _ ≤ (r^32+1) * (S.card : ℝ) * ∑ i ∈ S, row M H i t
      rw [mul_assoc (r^32+1)]
      exact mul_le_mul_of_nonneg_left (error_square H M S t) (by positivity)
  · rw [mean_add ha (hb.const_mul B), mean_const hL, mean_scale,
      mean_sum S (row M H) (fun i _ => row_int M T H L i)]
    refine (add_le_add (mul_le_of_le_one_left (by unfold A; positivity) (length_le s.hT hu))
      (mul_le_mul_of_nonneg_left (sum_le_sum (fun _ hi => row_mean s hL hu hi)) hB)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact error_cost s

end Chan.Cubic.SmallWindow
