import CubicRegular

/-! Integrability and bounded representatives for the genuine count. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic

lemma count_mono : Monotone count := by
  intro x y h
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (Finset.filter_subset_filter full
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono h)))

lemma bounded_on {a b : ℝ} {f : ℝ → ℝ} (hm : Measurable f)
    (hu : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) :
    Regular ((Ioc a b).indicator f) := by
  obtain ⟨M,hM⟩ := hu
  refine ⟨hm.indicator measurableSet_Ioc,max M 0,fun t => ?_⟩
  by_cases ht : t ∈ Ioc a b
  · rw [indicator_of_mem ht]
    exact (hM t (Ioc_subset_Icc_self ht)).trans (le_max_left ..)
  · rw [indicator_of_notMem ht,abs_zero]
    exact le_max_right ..

lemma restrict_cont {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Regular ((Ioc a b).indicator f) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hf.abs.continuousOn
  exact bounded_on hf.measurable ⟨M,fun _ h => hM (mem_image_of_mem _ h)⟩

lemma restrict_count {a b : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Regular ((Ioc a b).indicator (fun t => count (g t))) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hg.continuousOn
  refine bounded_on (count_mono.measurable.comp hg.measurable) ⟨count M,fun t h => ?_⟩
  rw [abs_of_nonneg (show 0 ≤ count (g t) from Nat.cast_nonneg _)]
  exact count_mono (hM (mem_image_of_mem _ h))

lemma restrict_centered {a b : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Regular ((Ioc a b).indicator (fun t => centered (g t))) := by
  have hu := restrict_count (a := a) (b := b) (hg.pow 3)
  have hv := restrict_cont (a := a) (b := b) (show Continuous (fun t => K₃ * g t) from continuous_const.mul hg)
  have hw := restrict_cont (a := a) (b := b)
    (show Continuous (fun t => C₄ * g t ^ ((3:ℝ)/4)) from
      continuous_const.mul (hg.rpow_const (fun _ => Or.inr (by norm_num))))
  convert (hu.sub hv).sub hw using 1
  funext t
  by_cases h : t ∈ Ioc a b <;> simp [h,centered]

lemma restrict_incr (a b H : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Regular ((Ioc a b).indicator (fun t => incr H (g t))) := by
  have hu := restrict_centered (a := a) (b := b) (hg.add (continuous_const (y := H)))
  have hv := restrict_centered (a := a) (b := b) hg
  convert hu.sub hv using 1
  funext t
  by_cases h : t ∈ Ioc a b <;> simp [h,incr]

lemma incr_integrable (a b H : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun t => incr H (g t)) (Ioc a b) ∧
    IntegrableOn (fun t => (incr H (g t))^2) (Ioc a b) := by
  have h := restrict_incr a b H hg
  refine ⟨(h.on_Ioc a b).congr_fun (fun t ht => indicator_of_mem ht _) measurableSet_Ioc,
    (h.square.on_Ioc a b).congr_fun ?_ measurableSet_Ioc⟩
  exact fun t ht => congrArg (fun z : ℝ => z^2) (indicator_of_mem ht _)

end Chan.Cubic
