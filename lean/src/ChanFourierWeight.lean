import ChanDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
Weighted averages on the actual root interval. The weight integrates to one.
Integration by parts gives cancellation at every nonzero real frequency.
-/

noncomputable section
open Real MeasureTheory Filter Finset
open scoped Real Topology

namespace Chan.SmallFourier

def avg (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in T..T * √2, 2*t*f t) / T^2

def wave (H a t : ℝ) : ℝ := cos (2 * π * a * (t + H/2))

theorem continuous_wave (H a : ℝ) : Continuous (wave H a) := by
  unfold wave
  fun_prop

theorem root_bounds {T : ℝ} (hT : 0 < T) :
    T ≤ T * √2 ∧ T * √2 ≤ 2*T := by
  have hs : 1 ≤ √(2:ℝ) := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg 2]
  have ht : √(2:ℝ) ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨le_mul_of_one_le_right hT.le hs, (mul_le_mul_of_nonneg_left ht hT.le).trans_eq
    (mul_comm T 2)⟩

theorem energy_avg {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    energy T f = avg T (fun t => f t ^ 2) := by
  rw [energy, avg, intervalIntegral.integral_of_le (root_bounds hT).1]

theorem avg_const {T : ℝ} (hT : 0 < T) (c : ℝ) :
    avg T (fun _ => c) = c := by
  unfold avg
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id,
    mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring

theorem avg_mul (T c : ℝ) (f : ℝ → ℝ) :
    avg T (fun t => c * f t) = c * avg T f := by
  unfold avg
  simp_rw [mul_left_comm (2 * _) c, intervalIntegral.integral_const_mul]
  ring

theorem avg_sub {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume T (T*√2))
    (hg : IntervalIntegrable g volume T (T*√2)) :
    avg T (fun t => f t - g t) = avg T f - avg T g := by
  unfold avg
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (hf.continuousOn_mul (by fun_prop))
    (hg.continuousOn_mul (by fun_prop)), sub_div]

theorem avg_add {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume T (T*√2))
    (hg : IntervalIntegrable g volume T (T*√2)) :
    avg T (fun t => f t + g t) = avg T f + avg T g := by
  unfold avg
  simp only [mul_add]
  rw [intervalIntegral.integral_add (hf.continuousOn_mul (by fun_prop))
    (hg.continuousOn_mul (by fun_prop)), add_div]

theorem avg_sum {T : ℝ} {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume T (T*√2)) :
    avg T (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, avg T (f i) := by
  unfold avg
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).continuousOn_mul (by fun_prop)),
    sum_div]

theorem avg_mono {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume T (T*√2))
    (hg : IntervalIntegrable g volume T (T*√2))
    (h : ∀ t : ℝ, f t ≤ g t) : avg T f ≤ avg T g := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg T)
  apply intervalIntegral.integral_mono_on (root_bounds hT).1
    (hf.continuousOn_mul (by fun_prop)) (hg.continuousOn_mul (by fun_prop))
  intro t ht
  exact mul_le_mul_of_nonneg_left (h t) (mul_nonneg (by norm_num) (hT.le.trans ht.1))

theorem avg_wave_le_one {T : ℝ} (hT : 0 < T) (H a : ℝ) :
    |avg T (wave H a)| ≤ 1 := by
  have hi := (continuous_wave H a).intervalIntegrable T (T*√2) (μ := volume)
  apply abs_le.mpr
  constructor
  · rw [← avg_const hT (-1)]
    exact avg_mono hT intervalIntegrable_const hi (fun _ => neg_one_le_cos _)
  · rw [← avg_const hT 1]
    exact avg_mono hT hi intervalIntegrable_const (fun _ => cos_le_one _)

private theorem wave_parts {T : ℝ} (hT : 0 < T) (H a : ℝ) :
    |2*π*a| * |∫ t in T..T*√2, 2*t*wave H a t| ≤ 8*T := by
  let c := 2*π*a
  let s := fun t : ℝ => sin (c*(t+H/2))
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := T) (b := T*√2) (u := fun t => 2*t) (u' := fun _ => (2:ℝ))
    (v := s) (v' := fun t => c * wave H a t)
    (fun t _ => by simpa using (hasDerivAt_id' t).const_mul (2:ℝ))
    (fun t _ => by
      convert (((hasDerivAt_id' t).add_const (H/2)).const_mul c).sin using 1
      change c * cos (c*(t+H/2)) = _
      ring)
    intervalIntegrable_const ((continuous_const.mul (continuous_wave H a)).intervalIntegrable _ _)
  simp_rw [mul_left_comm (2 * _) c, intervalIntegral.integral_const_mul] at hp
  have hs (t : ℝ) : |s t| ≤ 1 := abs_sin_le_one _
  have hi : |∫ t in T..T*√2, s t| ≤ T := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := T) (b := T*√2) (f := s) (C := 1) (fun t _ => by simpa using hs t)
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr (root_bounds hT).1)] at h
    linarith [(root_bounds hT).2]
  have hb (t : ℝ) (ht : 0 ≤ t) : |2*t*s t| ≤ 2*t := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*t)]
    exact mul_le_of_le_one_right (by positivity) (hs t)
  have he : |2 * ∫ t in T..T*√2, s t| ≤ 2*T := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
  rw [← abs_mul, hp]
  refine (abs_sub _ _).trans ?_
  have h₁ := (abs_sub _ _).trans (add_le_add (hb (T*√2) (by positivity)) (hb T hT.le))
  linarith [(root_bounds hT).2]

theorem avg_wave_decay {T a : ℝ} (hT : 0 < T) (ha : a ≠ 0) (H : ℝ) :
    |avg T (wave H a)| ≤ 8 / (T * |a|) := by
  have hs : 1 ≤ |2*π| := by rw [abs_of_pos (by positivity)]; linarith [one_le_pi_div_two]
  have h := wave_parts hT H a
  rw [abs_mul] at h
  unfold avg
  rw [abs_div, abs_of_pos (by positivity : 0 < T^2)]
  apply (div_le_div_iff₀ (by positivity : 0 < T^2) (by positivity : 0 < T * |a|)).mpr
  have h' := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (abs_nonneg a) hs) (abs_nonneg _)).trans h
  linarith only [mul_le_mul_of_nonneg_right h' hT.le]

theorem avg_wave_min {T a : ℝ} (hT : 0 < T) (ha : a ≠ 0) (H : ℝ) :
    |avg T (wave H a)| ≤ 8 * min 1 (1 / (T * |a|)) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  refine le_min ((avg_wave_le_one hT _ _).trans (by norm_num)) ?_
  simpa only [mul_one_div] using avg_wave_decay hT ha H

theorem avg_wave_zero {T : ℝ} (hT : 0 < T) (H : ℝ) : avg T (wave H 0) = 1 := by
  unfold wave
  simp only [mul_zero, zero_mul, cos_zero]
  exact avg_const hT 1

theorem avg_wave_pair (T H a b : ℝ) :
    avg T (fun t => wave H a t * wave H b t) =
      (avg T (wave H (a-b)) + avg T (wave H (a+b))) / 2 := by
  have hh : (fun t => wave H a t * wave H b t) =
      fun t => 1/2 * (wave H (a-b) t + wave H (a+b) t) := by
    funext t
    unfold wave
    rw [mul_sub, mul_add (2 * π), sub_mul, add_mul, cos_sub, cos_add]
    ring
  rw [hh, avg_mul, avg_add ((continuous_wave _ _).intervalIntegrable _ _)
    ((continuous_wave _ _).intervalIntegrable _ _)]
  ring

/-- One extra whole period suffices, independently of the initial phase. -/
private theorem periodic_integral_bound {f : ℝ → ℝ} (hp : Function.Periodic f 1)
    (hi : ∀ a b, IntervalIntegrable f volume a b) (hf : ∀ t, 0 ≤ f t)
    {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (h : (∫ t in (0:ℝ)..1, f t) ≤ c) :
    (∫ t in a..b, f t) ≤ (b-a+1)*c := by
  let n : ℤ := ⌈b-a⌉
  have hn : b - a ≤ (n:ℝ) := Int.le_ceil _
  have hn' : (n:ℝ) < b - a + 1 := Int.ceil_lt_add_one _
  have hx : b ≤ a + n • (1:ℝ) := by rw [zsmul_eq_mul, mul_one]; linarith
  refine (intervalIntegral.integral_mono_interval le_rfl hab hx
    (Eventually.of_forall hf) (hi a _)).trans ?_
  rw [hp.intervalIntegral_add_zsmul_eq n a hi, hp.intervalIntegral_add_eq a 0, zero_add,
    zsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left h (by linarith : (0:ℝ) ≤ n)).trans
    (mul_le_mul_of_nonneg_right hn'.le hc)

theorem avg_periodic_bound {T p c : ℝ} (hp : 0 < p) (hpT : p ≤ T)
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) (hi : ∀ a b, IntervalIntegrable f volume a b)
    (hpos : ∀ t, 0 ≤ f t) (hc : 0 ≤ c) (h : (∫ t in (0:ℝ)..1, f t) ≤ c)
    (d : ℝ) (hint : IntervalIntegrable (fun t => f (t / p + d)) volume T (T*√2)) :
    avg T (fun t => f (t / p + d)) ≤ 8 * c := by
  have hT := hp.trans_le hpT
  obtain ⟨hl, hu⟩ := root_bounds hT
  have hl' := add_le_add_left (div_le_div_of_nonneg_right hl hp.le) d
  have hper := periodic_integral_bound hf hi hpos hl' hc h
  have hlen : p*(T*√2/p+d - (T/p+d) + 1) ≤ 2*T := by
    field_simp
    linarith
  unfold avg
  apply (div_le_iff₀ (by positivity : 0 < T^2)).mpr
  calc
    _ ≤ ∫ t in T..T*√2, 4*T * f (t/p + d) := by
      apply intervalIntegral.integral_mono_on hl (hint.continuousOn_mul (by fun_prop))
        (hint.const_mul _)
      intro t ht
      exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (hpos _)
    _ = 4*T * (p * ∫ x in T/p+d..T*√2/p+d, f x) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div_add f hp.ne',
        smul_eq_mul]
    _ ≤ 4*T * (p * ((T*√2/p+d - (T/p+d) + 1)*c)) := by gcongr
    _ ≤ 8*c*T^2 := by
      rw [← mul_assoc p]
      convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen hc)
        (show 0 ≤ 4*T by positivity) using 1
      ring

private theorem pointwise_square_change (x y : ℝ) {s : ℝ} (hs : 0 < s) :
    |x^2-y^2| ≤ 1/s * y^2 + (s+1) * (x-y)^2 := by
  rw [abs_le]
  constructor
  · field_simp
    nlinarith [sq_nonneg (s*(x-y)+y), mul_nonneg hs.le (sq_nonneg (x-y))]
  · field_simp
    nlinarith [sq_nonneg (s*(x-y)-y)]

theorem avg_square_change {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    (f g : ℝ → ℝ) (hf : IntervalIntegrable (fun t => f t ^ 2) volume T (T*√2))
    (hg : IntervalIntegrable (fun t => g t ^ 2) volume T (T*√2))
    (hd : IntervalIntegrable (fun t => (f t-g t)^2) volume T (T*√2)) :
    |energy T f - energy T g| ≤ 1/s * energy T g +
      (s+1) * energy T (fun t => f t-g t) := by
  rw [energy_avg hT, energy_avg hT, energy_avg hT, ← avg_sub hf hg,
    ← avg_mul, ← avg_mul, ← avg_add (hg.const_mul _) (hd.const_mul _)]
  have h : ∀ t, |f t ^ 2 - g t ^ 2| ≤ 1/s * g t ^ 2 + (s+1)*(f t-g t)^2 :=
    fun t => pointwise_square_change _ _ hs
  refine le_trans ?_ (avg_mono hT (hf.sub hg).abs
    ((hg.const_mul _).add (hd.const_mul _)) h)
  unfold avg
  rw [abs_div, abs_of_pos (by positivity : 0 < T^2)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg T)
  apply (intervalIntegral.abs_integral_le_integral_abs (root_bounds hT).1).trans
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (root_bounds hT).1] at ht
  have : 0 < t := hT.trans_le ht.1
  dsimp only
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*t)]

end Chan.SmallFourier
