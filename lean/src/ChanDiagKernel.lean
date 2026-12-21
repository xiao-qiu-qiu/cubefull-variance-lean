import ChanDefs
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Estimates for the diagonal integrand on the positive half-line. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Chan.Diagonal

/-- The argument is measured in units of the natural base scale. -/
def kernel (x : ℝ) : ℝ := F (x ^ ((-3 : ℝ) / 2))

def envelope (x : ℝ) : ℝ := min 1 (x ^ ((-3 : ℝ) / 2))

lemma continuous_F : Continuous F := by
  have h : Continuous (fun u : ℝ => u * (1 - u)) := by fun_prop
  exact ContinuousOn.comp_fract'' h.continuousOn (by norm_num)

lemma kernel_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt kernel x :=
  continuous_F.continuousAt.comp (continuousAt_id.rpow_const (Or.inl hx.ne'))

lemma kernel_nonneg (x : ℝ) : 0 ≤ kernel x :=
  mul_nonneg (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)

lemma envelope_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ envelope x :=
  le_min zero_le_one (Real.rpow_nonneg hx.le _)

lemma kernel_le_envelope {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    kernel y ≤ envelope x := by
  have hy := hx.trans_le hxy
  let t := y ^ ((-3 : ℝ) / 2)
  have ht : 0 ≤ t := Real.rpow_nonneg hy.le _
  have hf : Int.fract t ≤ t := by
    rw [Int.fract]
    exact sub_le_self _ (Int.cast_nonneg (Int.floor_nonneg.mpr ht))
  have h : kernel y ≤ Int.fract t :=
    mul_le_of_le_one_right (Int.fract_nonneg t) (sub_le_self _ (Int.fract_nonneg t))
  exact le_min (h.trans (Int.fract_lt_one t).le)
    ((h.trans hf).trans (Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)))

lemma envelope_integrable : IntegrableOn envelope (Ioi 0) := by
  have hm : Measurable envelope := by unfold envelope; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (envelope_nonneg hx.1)]
    exact min_le_left _ _
  · have hi := integrableOn_Ioi_rpow_of_lt (a := (-3 : ℝ) / 2) (by norm_num) zero_lt_one
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (envelope_nonneg (zero_lt_one.trans hx))]
    exact min_le_right _ _

lemma kernel_integrable : IntegrableOn kernel (Ioi 0) := by
  have hm : Measurable kernel := continuous_F.measurable.comp (by fun_prop :
    Measurable (fun x : ℝ => x ^ ((-3 : ℝ) / 2)))
  apply envelope_integrable.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (kernel_nonneg x)]
  exact kernel_le_envelope hx le_rfl

lemma kernel_integral_pos : 0 < ∫ x in Ioi 0, kernel x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall kernel_nonneg)
    kernel_integrable).mpr
  have hsub : Ioi (1 : ℝ) ⊆ Function.support kernel ∩ Ioi 0 := by
    intro x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    refine ⟨?_, hx'⟩
    have hp := Real.rpow_pos_of_pos hx' ((-3 : ℝ) / 2)
    have hl := Real.rpow_lt_one_of_one_lt_of_neg (mem_Ioi.mp hx) (by norm_num : (-3 : ℝ)/2 < 0)
    rw [Function.mem_support, kernel, F, Int.fract_eq_self.mpr ⟨hp.le, hl⟩]
    exact (mul_pos hp (sub_pos.mpr hl)).ne'
  exact lt_of_lt_of_le (by simp : 0 < volume (Ioi (1 : ℝ))) (measure_mono hsub)

lemma summable_zeta {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)

lemma zeta_pos {s : ℝ} (hs : 1 < s) : 0 < zeta s :=
  (summable_zeta hs).tsum_pos (fun _ => by positivity) 0 (by positivity)

end Chan.Diagonal
