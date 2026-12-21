import CubicSmallScale
import ChanContinuous

/-!
# Real interval means and the first moment of the small bases

We normalize by T, including for a proper subinterval of (T, 2T].
Translating the sawtooth leaves only two endpoint integrals of length H.
-/

noncomputable section
open MeasureTheory Finset Filter

namespace Chan.Cubic

namespace SmallWindow

def mean (T L : ℝ) (f : ℝ → ℝ) : ℝ := (∫ t in Set.Ioc T L, f t) / T

variable {T L : ℝ} {f g : ℝ → ℝ}

lemma mean_const (hL : T ≤ L) (c : ℝ) :
    mean T L (fun _ => c) = (L-T)/T * c := by
  rw [mean, setIntegral_const, Real.volume_real_Ioc_of_le hL, smul_eq_mul]
  ring

lemma mean_scale (T L c : ℝ) (f : ℝ → ℝ) :
    mean T L (fun t => c * f t) = c * mean T L f := by
  rw [mean, mean, integral_const_mul, mul_div_assoc]

lemma mean_add (hf : IntegrableOn f (Set.Ioc T L)) (hg : IntegrableOn g (Set.Ioc T L)) :
    mean T L (fun t => f t + g t) = mean T L f + mean T L g := by
  rw [mean, mean, mean, integral_add hf hg, add_div]

lemma mean_sub (hf : IntegrableOn f (Set.Ioc T L)) (hg : IntegrableOn g (Set.Ioc T L)) :
    mean T L (fun t => f t - g t) = mean T L f - mean T L g := by
  rw [mean, mean, mean, integral_sub hf hg, sub_div]

lemma mean_sum {ι : Type} (s : Finset ι) (u : ι → ℝ → ℝ)
    (hu : ∀ i ∈ s, IntegrableOn (u i) (Set.Ioc T L)) :
    mean T L (fun t => ∑ i ∈ s, u i t) = ∑ i ∈ s, mean T L (u i) := by
  unfold mean
  rw [integral_finsetSum _ hu, Finset.sum_div]

lemma mean_bound (hT : 0 < T) (hg : IntegrableOn g (Set.Ioc T L))
    (h : ∀ t, |f t| ≤ g t) : |mean T L f| ≤ mean T L g := by
  rw [mean, mean, abs_div, abs_of_pos hT, ← Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (norm_integral_le_of_norm_le hg
    (Eventually.of_forall fun t => (Real.norm_eq_abs _).le.trans (h t))) hT.le

lemma length_le (hT : 0 < T) (hu : L ≤ 2*T) : (L-T)/T ≤ 1 :=
  (div_le_one hT).mpr (by linarith)

lemma regular_shift (H p : ℝ) : Regular (fun t => saw ((t+H)/p)) :=
  ⟨saw_meas.comp (by fun_prop : Measurable (fun t : ℝ => (t+H)/p)), 1, fun _ => saw_bound _⟩

lemma regular_saw (p : ℝ) : Regular (fun t => saw (t/p)) :=
  ⟨saw_meas.comp (measurable_id.div_const p), 1, fun _ => saw_bound _⟩

lemma regular_increment (H p : ℝ) : Regular (diff H p) :=
  (regular_shift H p).sub (regular_saw p)

lemma regular_part (H : ℝ) (S : Finset Base) : Regular (part H S) :=
  Regular.sum S (u := fun i => diff H (base i)) fun _ _ => regular_increment _ _

lemma part_abs (H : ℝ) (S : Finset Base) (t : ℝ) : |part H S t| ≤ S.card * (2 : ℝ) := by
  unfold part
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, (2 : ℝ) := by
      apply sum_le_sum
      intro i _
      exact (abs_sub _ _).trans ((add_le_add (saw_bound _) (saw_bound _)).trans (by norm_num))
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private lemma shift_bound {H : ℝ} (hH : 0 ≤ H) (hL : T ≤ L) (p : ℝ) :
    |∫ t in Set.Ioc T L, diff H p t| ≤ 2*H := by
  let f := fun t : ℝ => saw (t/p)
  have hf : Regular f := regular_saw p
  have hedge (a : ℝ) : |∫ t in a..a+H, f t| ≤ H := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ a+H), ← Real.norm_eq_abs]
    have h := norm_setIntegral_le_of_norm_le_const (f := f) (C := 1)
      (measure_Ioc_lt_top (μ := volume) (a := a) (b := a+H))
      (fun t _ => (Real.norm_eq_abs _).le.trans (saw_bound _))
    simpa only [Real.volume_real_Ioc_of_le (by linarith : a ≤ a+H),
      one_mul, add_sub_cancel_left] using h
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hf.interval T (T+H)) (hf.interval (T+H) (L+H))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hf.interval T L) (hf.interval L (L+H))
  change |∫ t in Set.Ioc T L, f (t+H) - f t| ≤ _
  rw [← intervalIntegral.integral_of_le hL, intervalIntegral.integral_sub
    ((regular_shift H p).interval ..) (hf.interval ..), intervalIntegral.integral_comp_add_right f]
  rw [abs_le]
  constructor <;> linarith only [ha, hb, abs_le.mp (hedge T), abs_le.mp (hedge L)]

lemma first_bound {H r : ℝ} {S : Finset Base} (s : Scale T H S r) (hL : T ≤ L) :
    |mean T L (part H S)| ≤ 8/r := by
  have hr := s.hr
  have hH := zero_lt_one.trans_le s.hH
  have htime : T = H * r^16 := by rw [← s.time, mul_div_cancel₀ _ hH.ne']
  unfold mean part
  rw [integral_finsetSum _ (fun i _ => (regular_increment H (base i)).on_Ioc T L),
    abs_div, abs_of_pos s.hT]
  calc
    _ ≤ (∑ _i ∈ S, 2*H) / T :=
      div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
        (sum_le_sum fun i _ => shift_bound hH.le hL (base i))) s.hT.le
    _ ≤ 4*r^14 * (2*H) / T := by
      rw [sum_const, nsmul_eq_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right s.size
        (by positivity)) s.hT.le
    _ = 8/r^2 := by
      rw [htime]
      field_simp
      norm_num
    _ ≤ 8/r := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by simpa using pow_le_pow_right₀ hr (by decide : 1 ≤ 2))

end SmallWindow

open SmallWindow

theorem small_first : ∃ C : ℝ, 0 < C ∧ ∀ (T H L : ℝ) (S : Finset Base),
    Short T H → T ≤ L → L ≤ 2*T → (Dominant T H S ∨ Minor T H S) →
    |(∫ t in Set.Ioc T L, part H S t) / T| ≤
      C * H ^ ((3 : ℝ)/8) / (T/H) ^ ((1 : ℝ)/800) := by
  refine ⟨8, by norm_num, ?_⟩
  intro T H L S hs hL _ hS
  obtain ⟨r, s⟩ := scale hs hS
  refine (first_bound s hL).trans ?_
  rw [mul_div_assoc, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left (s.loss (by norm_num)) (by norm_num)

end Chan.Cubic
