import CubicDefs
import ChanContinuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weighted Cauchy for a countable sum of real discrepancies. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Chan.Cubic

set_option maxHeartbeats 650000 in
private theorem energy_limit {T M : ℝ} (ht : 0 < T) {g : Finset Base → ℝ → ℝ}
    {f : ℝ → ℝ} (hf : Regular f) (hg : ∀ s, Regular (g s))
    (hs : ∀ t, Tendsto (fun s => g s t) atTop (𝓝 (f t)))
    (hm : ∀ s, energy T (g s) ≤ M) : energy T f ≤ M := by
  obtain ⟨B,hB⟩ := hf.2
  let h (s : Finset Base) (x : ℝ) := min (g s x ^ 2) (B^2)
  have hh (s) : Regular (h s) := by
    refine ⟨(hg s).square.1.min measurable_const,B^2,fun t => ?_⟩
    exact (abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))).le.trans (min_le_right _ _)
  let μ := volume.restrict (Ioc T (T * Real.sqrt 2))
  have hd : Tendsto (fun s => ∫ x, 2*x*h s x ∂μ) atTop (𝓝 (∫ x, 2*x*f x^2 ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => 2*t*B^2)
    · exact Eventually.of_forall (fun s => ((hh s).wt ht).aestronglyMeasurable)
    · refine Eventually.of_forall (fun s => ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx' := ht.trans hx.1
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0<2*x)]
      have he : |h s x| ≤ B^2 :=
        (abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))).le.trans (min_le_right _ _)
      exact mul_le_mul_of_nonneg_left he (by positivity)
    · exact (Regular.const _).wt ht
    · filter_upwards with x
      have hx : f x^2 ≤ B^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) _
      have hy : Tendsto (fun s => h s x) atTop (𝓝 (min (f x^2) (B^2))) :=
        ((hs x).pow 2).min tendsto_const_nhds
      rw [min_eq_left hx] at hy
      exact tendsto_const_nhds.mul hy
  refine le_of_tendsto' (hd.div_const (T^2)) fun s => ?_
  exact (avg_mono ht (hh s) (hg s).square (fun _ _ => min_le_left _ _)).trans (hm s)

theorem energy_series {T M : ℝ} (ht : 0 < T) (hm : 0 ≤ M) {u : Base → ℝ → ℝ}
    {f : ℝ → ℝ} (hf : Regular f) (hu : ∀ i, Regular (u i))
    (hs : ∀ t, HasSum (fun i => u i t) (f t)) {w : Base → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsw : Summable w)
    (hz : ∀ i, w i = 0 → ∀ t, u i t = 0)
    (he : ∀ i, 0 < w i → energy T (u i) ≤ M * w i^2) :
    energy T f ≤ M * (∑' i, w i)^2 := by
  classical
  refine energy_limit ht (g := fun s t => ∑ i ∈ s, u i t) hf
    (fun s => Regular.sum s fun i _ => hu i) hs ?_
  intro s
  let S := s.filter (fun i => 0 < w i)
  have h₀ (t : ℝ) : ∑ i ∈ s, u i t = ∑ i ∈ S, u i t := by
    apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro i hi hi'
    have h : ¬ 0 < w i := fun hu => hi' (Finset.mem_filter.mpr ⟨hi,hu⟩)
    exact hz i (le_antisymm (le_of_not_gt h) (hw i)) t
  simp_rw [h₀]
  have hp : ∀ i ∈ S, 0 < w i := fun _ hi => (Finset.mem_filter.mp hi).2
  have hsum := hsw.sum_le_tsum S (fun i _ => hw i)
  have hn : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg fun i _ => hw i
  refine (energy_sum ht S w (u := u) (fun i _ => hu i) hp).trans ?_
  have h' : ∑ i ∈ S, (w i)⁻¹ * energy T (u i) ≤ M * ∑ i ∈ S, w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := hp i hi
    refine (mul_le_mul_of_nonneg_left (he i h) (by positivity : 0 ≤ (w i)⁻¹)).trans_eq ?_
    field_simp
  refine (mul_le_mul_of_nonneg_left h' hn).trans ?_
  rw [mul_left_comm,← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hsum _) hm

end Chan.Cubic
