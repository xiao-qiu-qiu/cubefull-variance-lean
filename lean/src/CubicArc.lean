import CubicLogSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The short interval gives one factor of decay on the positive spectrum. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic
open Transition Block

theorem window_transform {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    trans r (window s) = ∫ x in -s..0, exponential (r*x) := by
  have he : window s = (Ico (-s) 0).indicator (fun _ => (1:ℝ)) := by
    funext x
    simp only [window,step,indicator_apply,mem_Ici,mem_Ico]
    split_ifs <;> grind
  rw [trans,he,intervalIntegral.integral_of_le (neg_nonpos.mpr hs),
    ← integral_Ico_eq_integral_Ioc,← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ico (-s) 0 <;> simp [hx]

lemma arc_length_le {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    ‖trans r (window s)‖ ≤ s := by
  rw [window_transform hs,intervalIntegral.integral_of_le (neg_nonpos.mpr hs)]
  have he : (∫ x in Ioc (-s) (0:ℝ), ‖exponential (r*x)‖) = s := by
    simp only [exp_norm,setIntegral_const,Real.volume_real_Ioc_of_le (neg_nonpos.mpr hs),
      smul_eq_mul,zero_sub,neg_neg,mul_one]
  exact (norm_integral_le_integral_norm _).trans_eq he

theorem arc_decay {a b r : ℝ} (hr : 0 < r) :
    ‖∫ x in a..b, exponential (r*x)‖ ≤ 1/r := by
  let c := 2 * (Real.pi:ℂ) * r * Complex.I
  have hc : ‖c‖ = 2 * Real.pi * r := by
    simp [c,abs_of_pos hr,abs_of_pos Real.pi_pos]
  have hp : 0 < ‖c‖ := by rw [hc]; positivity
  have he (x : ℝ) : exponential (r*x) = Complex.exp (c * x) := by
    unfold exponential c
    push_cast
    congr 1
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex (norm_pos_iff.mp hp),norm_div,← he,← he,hc]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity : 0 ≤ 2*Real.pi*r)).trans ?_
  rw [exp_norm,exp_norm]
  rw [div_le_div_iff₀ (by positivity) hr]
  nlinarith [Real.two_le_pi]

theorem arc_bound {J s : ℝ} (hj : 1 ≤ J) (hs : 0 ≤ s)
    (hl : s ≤ 2/J) (n : ℕ) :
    ‖trans (n/256) (window s)‖ ≤ 256 / max J (n:ℝ) := by
  have hj' := zero_lt_one.trans_le hj
  rcases le_total (n:ℝ) J with h|h
  · rw [max_eq_left h]
    exact (arc_length_le hs _).trans (hl.trans
      (div_le_div_of_nonneg_right (by norm_num) hj'.le))
  · have hn := hj'.trans_le h
    rw [max_eq_right h,window_transform hs]
    exact (arc_decay (by positivity : (0:ℝ) < n/256)).trans_eq (by ring)

end Chan.Cubic
