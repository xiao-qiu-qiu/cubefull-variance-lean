import CubicLocalLaw

/-! The normalization for real heights. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic
open SmallWindow

def draw (T H u : ℝ) : ℝ := incr H (T*u) / H^((3:ℝ)/8)

def deviation (T H u : ℝ) : ℝ := draw T H u ^ 2 - V₃

lemma draw_int (T H a b : ℝ) :
    IntegrableOn (draw T H) (Ioc a b) ∧
    IntegrableOn (fun u => draw T H u ^ 2) (Ioc a b) := by
  have he := incr_integrable a b H (show Continuous (fun u => T*u) by fun_prop)
  refine ⟨he.1.div_const _,?_⟩
  simp only [draw,div_pow]
  exact he.2.div_const _

lemma deviation_int (T H a b : ℝ) : IntegrableOn (deviation T H) (Ioc a b) :=
  (draw_int T H a b).2.sub (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne)

lemma integral_scale {T a b : ℝ} (ht : 0 < T) (ha : 0 < a) (hab : a ≤ b)
    (f : ℝ → ℝ) (Z : ℝ) :
    (∫ u in Ioc a b, f (T*u) / Z) = a * mean (a*T) (b*T) f / Z := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a := a) (b := b) f T
  rw [smul_eq_mul,intervalIntegral.integral_of_le hab,mul_comm T a,mul_comm T b,
    intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right hab ht.le)] at he
  rw [integral_div,mean,← he]
  congr 1
  field_simp

lemma deviation_eq {T H a y : ℝ} (ht : 0 < T) (hh : 0 < H) (ha : 0 < a) (hy : a ≤ y) :
    (∫ u in Ioc a y, deviation T H u) =
      a * (mean (a*T) (y*T) (fun t => incr H t ^ 2) -
        (y*T-a*T)/(a*T)*diag H) / H^((3:ℝ)/4) +
        (y-a) * (diag H / H^((3:ℝ)/4) - V₃) := by
  unfold deviation
  rw [integral_sub (draw_int T H a y).2 (integrableOn_const (measure_Ioc_lt_top ..).ne),
    setIntegral_const,Real.volume_real_Ioc_of_le hy,smul_eq_mul]
  simp only [draw,div_pow,root_square hh]
  rw [integral_scale ht ha hy (fun t => incr H t^2)]
  field_simp
  ring

lemma cancel_bound {a X K Z Y : ℝ} (ha : 0 < a) (hz : 0 < Z)
    (h : |X| ≤ K * Z / Y) : |a * X / Z| ≤ a * K / Y := by
  rw [abs_div,abs_mul,abs_of_pos ha,abs_of_pos hz]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h ha.le) hz.le).trans_eq ?_
  rw [← mul_div_assoc,← mul_assoc,div_right_comm,mul_div_cancel_right₀ _ hz.ne']

theorem scaled_law (hm : AllMoments) :
    ∃ J K : ℝ, 1 ≤ J ∧ 0 < K ∧ ∀ {T H a : ℝ}, 0 < a → 0 < T → Short (a*T) H →
      J ≤ a*T/H → ∀ y ∈ Icc a (a*Real.sqrt 2),
      |∫ u in Ioc a y, draw T H u| ≤ a*K / (a*T/H)^((1:ℝ)/400000) ∧
      |∫ u in Ioc a y, deviation T H u| ≤ a*K / (a*T/H)^((1:ℝ)/400000) +
        a * |diag H / H^((3:ℝ)/4) - V₃| := by
  obtain ⟨J,K,hJ,hK,h⟩ := local_law hm
  refine ⟨J,K,hJ,hK,?_⟩
  intro T H a ha ht hs hj y hy
  have hh := hs.hpos
  have hlow := mul_le_mul_of_nonneg_right hy.1 ht.le
  have hu : y*T ≤ a*T*Real.sqrt 2 := by
    rw [mul_right_comm a]
    exact mul_le_mul_of_nonneg_right hy.2 ht.le
  obtain ⟨h1,h2⟩ := h hs hj hlow hu
  constructor
  · unfold draw
    rw [integral_scale ht ha hy.1 (incr H)]
    exact cancel_bound ha (by positivity) h1
  · rw [deviation_eq ht hh ha hy.1]
    refine (abs_add_le ..).trans (add_le_add (cancel_bound ha (by positivity) h2) ?_)
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hy.1)]
    exact mul_le_mul_of_nonneg_right (by linarith [hy.2,upper_end ha]) (abs_nonneg _)

end Chan.Cubic
