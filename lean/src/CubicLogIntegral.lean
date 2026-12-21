import CubicLogSum
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Retaining the continuous part of the third coordinate at low frequencies. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic
open Transition

private def logRate (r : ℝ) : ℂ := 1 + ((2*Real.pi*r : ℝ) : ℂ) * Complex.I

private lemma deriv_log_wave {x : ℝ} (hx : 0 < x) (r : ℝ) :
    HasDerivAt (fun y : ℝ => (y:ℂ) * exponential (r*Real.log y))
      (logRate r * exponential (r*Real.log x)) x := by
  have hd := ((Real.hasDerivAt_log hx.ne').const_mul r).ofReal_comp
  have he := ((hd.const_mul (2 * (Real.pi : ℂ))).mul_const Complex.I).cexp
  have hz : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  convert ((hasDerivAt_id' x).ofReal_comp.mul he) using 1
  · rfl
  · unfold logRate exponential
    push_cast
    field_simp

theorem log_integral {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r) :
    ‖∫ x in Ioc a b, exponential (r*Real.log x)‖ ≤ (a+b)/r := by
  let f (x : ℝ) := exponential (r*Real.log x)
  have hb := ha.trans_le hab
  have hm : Measurable f := exp_meas.comp (measurable_const.mul Real.measurable_log)
  have hi : IntegrableOn f (Ioc a b) := Integrable.of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun _ => (exp_norm _).le))
  have h : IntervalIntegrable f volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi
  have he : logRate r * (∫ x in Ioc a b, f x) = (b:ℂ)*f b - (a:ℂ)*f a := by
    rw [← intervalIntegral.integral_of_le hab,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => (x:ℂ)*f x) ?_ (h.const_mul _)
    rw [uIcc_of_le hab]
    exact fun x hx => deriv_log_wave (ha.trans_le hx.1) r
  have hr' : r ≤ ‖logRate r‖ := by
    refine le_trans ?_ (Complex.im_le_norm _)
    simp only [logRate,Complex.add_im,Complex.one_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
    nlinarith [Real.two_le_pi]
  rw [le_div_iff₀ hr,mul_comm]
  refine (mul_le_mul_of_nonneg_right hr' (norm_nonneg _)).trans ?_
  change ‖logRate r‖ * ‖∫ x in Ioc a b, f x‖ ≤ a+b
  rw [← norm_mul,he]
  refine (norm_sub_le _ _).trans ?_
  simp only [f,norm_mul,exp_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,
    abs_of_pos ha,add_comm b,le_refl]

lemma dir_le_rem {a b ξ r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hξ : 0 < ξ) (hr : 0 < r) :
    ‖dir ξ r a b‖ ≤ ‖remSum ξ r a b‖ + (a+b)/(ξ*r) := by
  unfold remSum
  have h := log_integral ha hab (mul_pos hξ hr)
  linarith only [h,norm_sub_norm_le (dir ξ r a b)
    (∫ x in Ioc a b, exponential (ξ*r*Real.log x))]

end Chan.Cubic
