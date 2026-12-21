import CubicSmallMean
import ChanFourierApprox

/-!
# Fourier pairs on a single real interval

Away from resonance, the sum of the two positive frequencies is at least
the absolute difference. Both oscillatory integrals are therefore charged
to the same weight. At resonance only the sum frequency incurs an error,
with its original squared Fourier amplitude.
-/

noncomputable section
open MeasureTheory Finset Real
open scoped Real
open Chan.SmallFourier (wave continuous_wave amplitude abs_amplitude)

namespace Chan.Cubic.SmallWindow

def tone (H : ℝ) (m : ℕ) (i : Base) (t : ℝ) : ℝ :=
  amplitude (H / base i) m * wave H (m / base i) t

def polynomial (H : ℝ) (M : ℕ) (S : Finset Base) (t : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 M, ∑ i ∈ S, tone H m i t

def pair (T L H : ℝ) (m n : ℕ) (i j : Base) : ℝ :=
  mean T L fun t => tone H m i t * tone H n j t

def main (H : ℝ) (m n : ℕ) (i j : Base) : ℝ :=
  if i = j ∧ m = n then amplitude (H / base i) m ^ 2 / 2 else 0

def truncated (H : ℝ) (M : ℕ) (S : Finset Base) : ℝ :=
  ∑ m ∈ Icc 1 M, ∑ i ∈ S, amplitude (H / base i) m ^ 2 / 2

lemma regular_polynomial (H : ℝ) (M : ℕ) (S : Finset Base) :
    Regular (polynomial H M S) := by
  refine Regular.sum (Icc 1 M) (u := fun m t => ∑ i ∈ S, tone H m i t) ?_
  intro m _
  apply Regular.sum S (u := tone H m)
  intro i _
  exact Regular.scale _ (f := wave H (m / base i))
    ⟨(continuous_wave _ _).measurable, 1, fun _ => abs_cos_le_one _⟩

variable {T H L a b r : ℝ} {S : Finset Base}

private lemma wave_decay (hT : 0 < T) (hL : T ≤ L) (ha : a ≠ 0) (H : ℝ) :
    |mean T L (wave H a)| ≤ 1 / (T * |a|) := by
  have hz : 2*π*a ≠ 0 := mul_ne_zero (by positivity) ha
  have he (x y : ℝ) : |sin x - sin y| ≤ 2*π := by
    refine (abs_sub _ _).trans ((add_le_add (abs_sin_le_one _) (abs_sin_le_one _)).trans ?_)
    linarith only [one_le_pi_div_two]
  have hint : |∫ t in Set.Ioc T L, wave H a t| ≤ 1 / |a| := by
    rw [← intervalIntegral.integral_of_le hL]
    unfold wave
    simp_rw [mul_add (2*π*a)]
    rw [intervalIntegral.integral_comp_mul_add cos hz, integral_cos, smul_eq_mul,
      abs_mul, abs_inv, abs_mul, abs_of_pos (by positivity : 0 < 2*π), inv_mul_eq_div]
    refine (div_le_div_of_nonneg_right (he _ _) (by positivity)).trans_eq ?_
    field_simp
  rw [mean, abs_div, abs_of_pos hT, div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right hint hT.le

private lemma wave_min (hT : 0 < T) (hL : T ≤ L) (hu : L ≤ 2*T)
    (ha : a ≠ 0) (H : ℝ) :
    |mean T L (wave H a)| ≤ min 1 (1 / (T * |a|)) := by
  refine le_min ?_ (wave_decay hT hL ha H)
  refine (mean_bound hT ((Regular.const 1).on_Ioc T L) (fun _ => abs_cos_le_one _)).trans ?_
  rw [mean_const hL, mul_one]
  exact length_le hT hu

private lemma wave_pair (T L H a b : ℝ) :
    mean T L (fun t => wave H a t * wave H b t) =
      (mean T L (wave H (a-b)) + mean T L (wave H (a+b))) / 2 := by
  have he : (fun t => wave H a t * wave H b t) =
      fun t => 1/2 * (wave H (a-b) t + wave H (a+b) t) := by
    funext t
    unfold wave
    rw [mul_sub, mul_add (2 * π), sub_mul, add_mul, cos_sub, cos_add]
    ring
  rw [he, mean_scale, mean_add (continuous_wave _ _).integrableOn_Ioc
    (continuous_wave _ _).integrableOn_Ioc]
  ring

private lemma pair_eq (T L H : ℝ) (m n : ℕ) (i j : Base) :
    pair T L H m n i j = amplitude (H / base i) m * amplitude (H / base j) n / 2 *
      (mean T L (wave H (m / base i - n / base j)) +
        mean T L (wave H (m / base i + n / base j))) := by
  have he : (fun t => tone H m i t * tone H n j t) =
      fun t => (amplitude (H / base i) m * amplitude (H / base j) n) *
        (wave H (m / base i) t * wave H (n / base j) t) := by
    funext t
    unfold tone
    ring
  rw [pair, he, mean_scale, wave_pair]
  ring

private lemma nonresonant (hT : 0 < T) (hL : T ≤ L) (hu : L ≤ 2*T)
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (H : ℝ) :
    |mean T L (wave H (a-b)) + mean T L (wave H (a+b))| ≤
      2 * min 1 (1 / (T * |a-b|)) := by
  have hd := sub_ne_zero.mpr hne
  have hs := add_pos ha hb
  have hle : |a-b| ≤ |a+b| := by
    rw [abs_of_pos hs]
    simpa only [abs_of_pos ha, abs_of_pos hb] using abs_sub a b
  rw [two_mul]
  refine (abs_add_le _ _).trans (add_le_add (wave_min hT hL hu hd H)
    ((wave_min hT hL hu hs.ne' H).trans (min_le_min_left 1 ?_)))
  exact one_div_le_one_div_of_le (mul_pos hT (abs_pos.mpr hd))
    (mul_le_mul_of_nonneg_left hle hT.le)

private lemma resonance {i : Base} {m : ℕ} (s : Scale T H S r) (hL : T ≤ L)
    (hi : i ∈ S) (hm : 1 ≤ m) :
    |pair T L H m m i i - (L-T)/T * main H m m i i| ≤
      maxBase T H / T * main H m m i i := by
  have hp := base_pos (s.support i hi).1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let a := (m : ℝ) / base i
  have ha : 0 < a := by unfold a; positivity
  have hs : 0 < a+a := by positivity
  have hT := s.hT
  have hw : |mean T L (wave H (a+a))| ≤ maxBase T H / T := by
    refine (wave_decay hT hL hs.ne' H).trans ?_
    have hle : 1 ≤ maxBase T H * (a+a) := by
      calc
        _ ≤ base i * a := by rw [show base i * a = m from mul_div_cancel₀ _ hp.ne']; exact hm'
        _ ≤ maxBase T H * (a+a) :=
          mul_le_mul (s.support i hi).2 (le_add_of_nonneg_right ha.le) ha.le
            (hp.le.trans (s.support i hi).2)
    rw [abs_of_pos hs, div_le_div_iff₀ (by positivity) hT, one_mul, mul_left_comm]
    exact le_mul_of_one_le_right hT.le hle
  have hw0 : mean T L (wave H 0) = (L-T)/T := by
    have he : wave H 0 = fun _ => 1 := by funext t; simp [wave]
    rw [he, mean_const hL 1, mul_one]
  rw [pair_eq, sub_self, hw0, main, ite_eq_left (And.intro rfl rfl)]
  let d := amplitude (H / base i) m ^ 2 / 2
  have hd : 0 ≤ d := by unfold d; positivity
  rw [← sq, mul_add, mul_comm d ((L-T)/T), add_sub_cancel_left, abs_mul, abs_of_nonneg hd,
    mul_comm (maxBase T H / T)]
  exact mul_le_mul_of_nonneg_left hw hd

lemma pair_bound (s : Scale T H S r) (hL : T ≤ L) (hu : L ≤ 2*T)
    {i j : Base} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hi : i ∈ S) (hj : j ∈ S) :
    |pair T L H m n i j - (L-T)/T * main H m n i j| ≤
      4 * ((1 / (m : ℝ)) * (1 / (n : ℝ))) * oscWeight T m n i j +
        maxBase T H / T * main H m n i j := by
  have hT := s.hT
  by_cases he : i = j ∧ m = n
  · obtain ⟨rfl, rfl⟩ := he
    refine (resonance s hL hi hm).trans (le_add_of_nonneg_left ?_)
    unfold oscWeight
    positivity
  have hg := (s.support i hi).1
  have hg' := (s.support j hj).1
  have hf : (m : ℝ) / base i ≠ (n : ℝ) / base j :=
    fun h => he (freq_inj hg hg' hm hn h)
  have ha : 0 < (m : ℝ) / base i := div_pos (Nat.cast_pos.mpr hm) (base_pos hg)
  have hb : 0 < (n : ℝ) / base j := div_pos (Nat.cast_pos.mpr hn) (base_pos hg')
  rw [main, ite_eq_right he, mul_zero, mul_zero, sub_zero, add_zero, pair_eq, abs_mul,
    abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul (abs_amplitude hm _) (abs_amplitude hn _) (abs_nonneg _) (by positivity))
      (by norm_num : (0 : ℝ) ≤ 2))
    (nonresonant hT hL hu ha hb hf H) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold oscWeight
  ring

end Chan.Cubic.SmallWindow
