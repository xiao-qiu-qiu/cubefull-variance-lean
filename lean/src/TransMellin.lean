import ChanContinuous
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Tactic.LinearCombination

/-!
# Mellin transform of the sawtooth in the critical strip

Abel summation gives the integral of the floor on the half-plane of absolute
convergence. Removing the linear term identifies the entire part of zeta on
that half-plane. The integral of the remaining bounded function continues
to the right half-plane, where the identity theorem applies.
-/

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace Chan.Transition

private def sawTail : ℝ → ℂ := (Ioi 1).indicator (fun x => (saw x : ℂ))

private lemma sawTail_bound (x : ℝ) : ‖sawTail x‖ ≤ 1 := by
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · rw [sawTail, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
    exact saw_bound x
  · rw [sawTail, indicator_of_notMem hx, norm_zero]
    exact zero_le_one

private lemma sawTail_regular {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent sawTail (-s) ∧ DifferentiableAt ℂ (mellin sawTail) (-s) := by
  have hmeas : Measurable sawTail :=
    (Complex.continuous_ofReal.measurable.comp saw_meas).indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn sawTail (Ioi 0) := by
    refine (locallyIntegrableOn_const (1 : ℝ)).mono hmeas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by simpa only [norm_one] using sawTail_bound x
  have htop : sawTail =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
    refine isBigO_of_le _ fun x => ?_
    simpa only [neg_zero, Real.rpow_zero, norm_one] using sawTail_bound x
  have hzero : sawTail =O[𝓝[>] 0] (fun x : ℝ => x ^ (-((-s).re - 1))) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    rw [sawTail, indicator_of_notMem (not_lt.mpr hx.2.le : x ∉ Ioi 1), norm_zero]
    exact norm_nonneg _
  have hneg : (-s).re < 0 := by simpa only [Complex.neg_re, neg_lt_zero] using hs
  exact ⟨mellinConvergent_of_isBigO_rpow hloc htop hneg hzero (sub_one_lt _),
    mellin_differentiableAt_of_isBigO_rpow hloc htop hneg hzero (sub_one_lt _)⟩

private lemma zeta_floor_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-s - 1) * (⌊x⌋ : ℂ) := by
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs]
  · refine congrArg (s * ·) (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
    rw [← Int.natCast_floor_eq_floor (zero_lt_one.trans hx).le, Int.cast_natCast]
    rw [show -(s + 1) = -s - 1 by ring]
    simp [Nat.card_Icc, mul_comm]
  · refine isBigO_of_le _ fun n => ?_
    simp [Nat.card_Icc]

/-- The subtraction of the linear part leaves a convergent tail for every
positive real part. First identify its value to the right of the pole. -/
private lemma regularized_zeta_right {s : ℂ} (hs : 1 < s.re) :
    riemannZeta₀ s = 1 + s * mellin sawTail (-s) := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at hs
  have hsneg : (-s).re < -1 := by simpa only [Complex.neg_re, neg_lt_neg_iff] using hs
  have ht := (sawTail_regular (zero_lt_one.trans hs)).1
  simp_rw [MellinConvergent, sawTail, ← indicator_smul, IntegrableOn,
    integrable_indicator_iff measurableSet_Ioi, smul_eq_mul, IntegrableOn,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi zero_le_one)] at ht
  have h : riemannZeta s =
      s * (mellin sawTail (-s) + ∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-s)) := by
    rw [zeta_floor_integral hs]
    simp_rw [mellin, sawTail, ← indicator_smul, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (Ioi_subset_Ioi zero_le_one), smul_eq_mul]
    rw [← integral_add ht (integrableOn_Ioi_cpow_of_lt hsneg zero_lt_one)]
    refine congrArg (s * ·) (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
    have hpow : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
      rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one, div_mul_cancel₀ _ hx0]
    rw [saw, Complex.ofReal_sub, Complex.ofReal_intCast, hpow]
    ring
  rw [riemannZeta_eq_inv_sub_add hs1, integral_Ioi_cpow_of_lt hsneg zero_lt_one,
    Complex.ofReal_one, Complex.one_cpow, show -s + 1 = -(s - 1) by ring,
    neg_div_neg_eq, one_div] at h
  linear_combination h + mul_inv_cancel₀ (sub_ne_zero.mpr hs1)

private lemma regularized_zeta {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₀ s = 1 + s * mellin sawTail (-s) := by
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ riemannZeta₀ U :=
    differentiable_riemannZeta₀.differentiableOn.analyticOnNhd ho
  have hg : AnalyticOnNhd ℂ (fun z => 1 + z * mellin sawTail (-z)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => DifferentiableAt.differentiableWithinAt ?_) ho
    exact (differentiableAt_const _).add
      (differentiableAt_id.mul ((sawTail_regular hz).2.comp z differentiableAt_id.neg))
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have hv : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := hv.mem_nhds (by simp)
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 0).isPreconnected h2
    (eventually_of_mem hV fun _ hz => regularized_zeta_right hz) hs

/-- For the convention `saw x = ⌊x⌋ - x`, the Mellin transform at `-s` is
`ζ(s) / s`. The endpoint at one is immaterial for Lebesgue integration. -/
theorem saw_hasMellin {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    HasMellin (fun x => (saw x : ℂ)) (-s) (riemannZeta s / s) := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at hs'
  have hlow := hasMellin_cpow_Ioc 1 (s := -s)
    (by rw [Complex.neg_re, Complex.one_re]; linarith)
  simp only [Complex.cpow_one] at hlow
  have h := hasMellin_sub (sawTail_regular hs).1 hlow.1
  rw [hlow.2] at h
  have he : (fun x => sawTail x - (Ioc (0 : ℝ) 1).indicator (fun y => (y : ℂ)) x)
      =ᵐ[volume.restrict (Ioi 0)] fun x => (saw x : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (volume.restrict (Ioi 0)).ae_ne (1 : ℝ)] with x hx hx1
    rcases lt_or_gt_of_ne hx1 with hl | hg
    · rw [sawTail, indicator_of_notMem (not_lt.mpr hl.le : x ∉ Ioi 1),
        indicator_of_mem (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx, hl.le⟩),
        saw, Int.floor_eq_zero_iff.mpr ⟨le_of_lt hx, hl⟩]
      simp
    · rw [sawTail, indicator_of_mem (mem_Ioi.mpr hg),
        indicator_of_notMem (show x ∉ Ioc (0 : ℝ) 1 from fun h => hg.not_ge h.2), sub_zero]
  have he' := he.mono fun x hx => congrArg (fun z : ℂ => (x : ℂ) ^ (-s - 1) • z) hx
  refine ⟨Integrable.congr h.1 he', (integral_congr_ae ?_).trans (h.2.trans ?_)⟩
  · exact EventuallyEq.symm he'
  rw [eq_div_iff (Complex.ne_zero_of_re_pos hs), riemannZeta_eq_inv_sub_add hs1,
    regularized_zeta hs, show -s + 1 = -(s - 1) by ring, div_neg, one_div]
  linear_combination mul_inv_cancel₀ (sub_ne_zero.mpr hs1)

end Chan.Transition
