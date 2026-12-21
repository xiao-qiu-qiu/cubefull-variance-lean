import CubicCut
import CubicCount
import CubicDiagKernel
import TransZeta

/-!
# Continuous subtraction on the fourth-power axis

The continuous density is evaluated before truncating either index. The
period factors give precisely the weight c^(-5/4) in the second main term.
-/

noncomputable section
open MeasureTheory Set Filter

namespace Chan.Cubic

namespace Cont

def profile (t c x : ℝ) : ℝ := saw (t / period x c)

lemma regular_profile (t c : ℝ) : Regular (profile t c) := by
  refine ⟨?_, 1, fun _ => saw_bound _⟩
  exact saw_meas.comp (by unfold period; fun_prop :
    Measurable (fun x : ℝ => t / period x c))

private lemma profile_eq (t c : ℝ) :
    profile t c = fun x : ℝ => saw (t / c ^ ((5 : ℝ) / 3) / x ^ ((4 : ℝ) / 3)) := by
  funext x
  rw [profile, period, div_mul_eq_div_div_swap]

lemma profile_integrable {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IntegrableOn (profile t c) (Ioi 0) := by
  rw [profile_eq]
  exact Transition.saw_density_integrable (by norm_num) (by positivity)

lemma integral_profile {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    (∫ x in Ioi 0, profile t c x) =
      (riemannZeta ((3 : ℂ) / 4)).re * (t ^ ((3 : ℝ) / 4) / c ^ ((5 : ℝ) / 4)) := by
  rw [profile_eq, Transition.saw_density (by norm_num : (1 : ℝ) < 4/3) (by positivity),
    show (1 : ℝ) / (4/3) = 3/4 by norm_num, show ((3 / 4 : ℝ) : ℂ) = 3/4 by norm_num,
    Real.div_rpow ht.le (by positivity), ← Real.rpow_mul hc.le,
    show (5 : ℝ) / 3 * (3/4) = 5/4 by norm_num]

lemma regular_diff (H t c : ℝ) : Regular (fun v => diff H (period v c) t) :=
  (regular_profile (t+H) c).sub (regular_profile t c)

end Cont

open Cont

/-- Arbitrary bounded sets are allowed, including intervals meeting zero. -/
theorem diff_integrableOn (H t c : ℝ) {s : Set ℝ} (hs : Bornology.IsBounded s) :
    IntegrableOn (fun v => diff H (period v c) t) s := by
  obtain ⟨hm, C, hC⟩ := regular_diff H t c
  refine (integrableOn_const (C := C) hs.measure_lt_top.ne).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  exact (Real.norm_eq_abs _).le.trans (hC v)

theorem diff_integrableOn_Ioc (H t c a b : ℝ) :
    IntegrableOn (fun v => diff H (period v c) t) (Ioc a b) :=
  (regular_diff H t c).on_Ioc a b

theorem diff_integrableOn_Ioi {H t c : ℝ} (ht : 0 < t) (hH : 0 ≤ H) (hc : 0 < c) :
    IntegrableOn (fun v => diff H (period v c) t) (Ioi 0) :=
  (profile_integrable (add_pos_of_pos_of_nonneg ht hH) hc).sub (profile_integrable ht hc)

/-- Exact continuous increment for a fixed positive fifth-power base. -/
theorem diff_density {H t c : ℝ} (ht : 0 < t) (hH : 0 ≤ H) (hc : 0 < c) :
    (∫ v in Ioi 0, diff H (period v c) t) =
      (riemannZeta ((3 : ℂ) / 4)).re *
        ((t + H) ^ ((3 : ℝ) / 4) - t ^ ((3 : ℝ) / 4)) / c ^ ((5 : ℝ) / 4) := by
  have ht' := add_pos_of_pos_of_nonneg ht hH
  change (∫ v in Ioi 0, profile (t+H) c v - profile t c v) = _
  rw [integral_sub (profile_integrable ht' hc) (profile_integrable ht hc),
    integral_profile ht' hc, integral_profile ht hc]
  ring

/-- The signed sum of the full continuous rows gives the secondary centering. -/
theorem continuous_diff {t H : ℝ} (ht : 0 < t) (hH : 0 ≤ H) :
    HasSum (fun c : ℕ => wt c * ∫ v in Ioi 0, diff H (period v c) t)
      (C₄ * ((t + H) ^ ((3 : ℝ) / 4) - t ^ ((3 : ℝ) / 4))) := by
  rw [C₄, mul_comm _ A₃, mul_assoc]
  refine (summable_wt.hasSum.mul_right _).congr_fun ?_
  intro c
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [wt]
  rw [diff_density ht hH (by positivity : (0 : ℝ) < c)]
  ring

end Chan.Cubic
