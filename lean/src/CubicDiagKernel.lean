import CubicDefs
import ChanDiagKernel
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The cube-full diagonal and its two factors

The index zero is included in each series. Both coordinate axes contribute
zero. The arithmetic factor has a positive first term, and the integral has
a positive integrand on the entire interval (1, ∞).
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Chan.Cubic

namespace Diag

lemma F_nonneg (t : ℝ) : 0 ≤ F t :=
  mul_nonneg (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)

lemma F_le_min {t : ℝ} (ht : 0 ≤ t) : F t ≤ min 1 t := by
  have hf : F t ≤ Int.fract t :=
    mul_le_of_le_one_right (Int.fract_nonneg t) (sub_le_self _ (Int.fract_nonneg t))
  refine le_min (hf.trans (Int.fract_lt_one t).le) (hf.trans ?_)
  exact sub_le_self _ (Int.cast_nonneg (Int.floor_nonneg.mpr ht))

def kernel (x : ℝ) : ℝ := F (x ^ ((-4 : ℝ) / 3))

def envelope (x : ℝ) : ℝ := min 1 (x ^ ((-4 : ℝ) / 3))

lemma kernel_zero : kernel 0 = 0 := by
  simp [kernel, F, Real.zero_rpow (by norm_num : (-4 : ℝ) / 3 ≠ 0)]

lemma kernel_nonneg (x : ℝ) : 0 ≤ kernel x := F_nonneg _

lemma kernel_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt kernel x :=
  Chan.Diagonal.continuous_F.continuousAt.comp
    (continuousAt_id.rpow_const (Or.inl hx.ne'))

lemma kernel_measurable : Measurable kernel :=
  Chan.Diagonal.continuous_F.measurable.comp
    (by fun_prop : Measurable (fun x : ℝ => x ^ ((-4 : ℝ) / 3)))

lemma kernel_le_envelope {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    kernel y ≤ envelope x :=
  (F_le_min (Real.rpow_nonneg (hx.le.trans hxy) _)).trans
    (min_le_min_left _ (Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)))

lemma envelope_integrable : IntegrableOn envelope (Ioi 0) := by
  have hm : Measurable envelope := by unfold envelope; fun_prop
  have hn {x : ℝ} (hx : 0 < x) : 0 ≤ envelope x :=
    le_min zero_le_one (Real.rpow_nonneg hx.le _)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (hn hx.1)]
    exact min_le_left _ _
  · have hi := integrableOn_Ioi_rpow_of_lt (a := (-4 : ℝ) / 3) (by norm_num) zero_lt_one
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (hn (zero_lt_one.trans hx))]
    exact min_le_right _ _

lemma wt_nonneg (c : ℕ) : 0 ≤ wt c := by
  have hz := Chan.Diagonal.zeta_pos (by norm_num : (1 : ℝ) < 2)
  unfold wt dens
  split_ifs <;> positivity

lemma wt_le (c : ℕ) : wt c ≤ 1 / zeta 2 := by
  have hz := Chan.Diagonal.zeta_pos (by norm_num : (1 : ℝ) < 2)
  unfold wt dens
  split_ifs
  · apply mul_le_of_le_one_right (by positivity)
    exact Finset.prod_le_one₀ (fun _ _ => by positivity)
      (fun _ _ => div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity))
  · positivity

end Diag

open Diag

theorem kernel_integrable :
    IntegrableOn (fun v : ℝ => F (v ^ ((-4 : ℝ) / 3))) (Ioi 0) := by
  change IntegrableOn kernel (Ioi 0)
  apply envelope_integrable.mono' kernel_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (kernel_nonneg x)]
  exact kernel_le_envelope hx le_rfl

theorem kernel_integral_pos : 0 < ∫ v in Ioi (0 : ℝ), F (v ^ ((-4 : ℝ) / 3)) := by
  change 0 < ∫ v in Ioi 0, kernel v
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall kernel_nonneg)
    kernel_integrable).mpr
  have hsub : Ioi (1 : ℝ) ⊆ Function.support kernel ∩ Ioi 0 := by
    intro x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    refine ⟨?_, hx'⟩
    have hp := Real.rpow_pos_of_pos hx' ((-4 : ℝ) / 3)
    have hl := Real.rpow_lt_one_of_one_lt_of_neg (mem_Ioi.mp hx) (by norm_num : (-4 : ℝ)/3 < 0)
    rw [Function.mem_support, kernel, F, Int.fract_eq_self.mpr ⟨hp.le, hl⟩]
    exact (mul_pos hp (sub_pos.mpr hl)).ne'
  exact lt_of_lt_of_le (by simp : 0 < volume (Ioi (1 : ℝ))) (measure_mono hsub)

theorem summable_wt : Summable fun c : ℕ => wt c / (c : ℝ) ^ ((5 : ℝ) / 4) := by
  have hs := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 5/4)
  refine Summable.of_nonneg_of_le (fun c => div_nonneg (wt_nonneg c) (by positivity))
    (fun c => ?_) (hs.mul_left (1 / zeta 2))
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (wt_le c) (by positivity)

theorem A₃_pos : 0 < A₃ := by
  apply summable_wt.tsum_pos (fun c => div_nonneg (wt_nonneg c) (by positivity)) 1
  simp [wt, dens, Chan.Diagonal.zeta_pos (by norm_num : (1 : ℝ) < 2)]

theorem variance_pos : 0 < V₃ := mul_pos A₃_pos kernel_integral_pos

theorem summable_diag {H : ℝ} (hH : 0 ≤ H) :
    Summable fun i : Base => if good i.1 i.2 then F (H / base i) else 0 := by
  have hb := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 4/3)
  have hc := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 5/3)
  have hs := hb.mul_of_nonneg hc (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun i => by split_ifs; exact F_nonneg _; exact le_rfl)
    (fun i => ?_) (hs.mul_left H)
  have hP : 0 ≤ base i := by unfold base period; positivity
  have ht := div_nonneg hH hP
  rw [one_div, one_div, ← mul_inv, ← div_eq_mul_inv]
  split_ifs
  · exact (F_le_min ht).trans (min_le_right _ _)
  · exact ht

end Chan.Cubic
