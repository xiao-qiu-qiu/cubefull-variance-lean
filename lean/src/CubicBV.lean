import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Tactic.Choose

/-!
# Transfer from uniform primitive bounds to a fixed real BV weight

A common shift turns the Jordan decomposition into a difference of
nonnegative decreasing weights. The second mean value theorem then uses
only primitives starting at the left endpoint, even for weights with jumps.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace Chan.Cubic

private lemma decreasing_parts {a b : ℝ} {w : ℝ → ℝ}
    (hw : BoundedVariationOn w (Icc a b)) :
    ∃ p q : ℝ → ℝ, AntitoneOn p (Icc a b) ∧ 0 ≤ p b ∧
      AntitoneOn q (Icc a b) ∧ 0 ≤ q b ∧ w = p - q := by
  obtain ⟨p, q, hp, hq, he⟩ := hw.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  let C := max (p b) (q b)
  refine ⟨fun u => C - q u, fun u => C - p u, ?_, sub_nonneg.mpr (le_max_right _ _),
    ?_, sub_nonneg.mpr (le_max_left _ _), ?_⟩
  · exact fun _ hx _ hy hxy => sub_le_sub_left (hq hx hy hxy) C
  · exact fun _ hx _ hy hxy => sub_le_sub_left (hp hx hy hxy) C
  · rw [he]
    funext u
    simp only [Pi.sub_apply, sub_sub_sub_cancel_left]

private lemma decreasing_mul {a b : ℝ} {p f : ℝ → ℝ} (hab : a ≤ b)
    (hp : AntitoneOn p (Icc a b)) (hp0 : 0 ≤ p b) (hf : IntegrableOn f (Ioc a b)) :
    IntegrableOn (fun u => p u * f u) (Ioc a b) := by
  have hm : AntitoneOn p (uIcc a b) := by rwa [uIcc_of_le hab]
  have hi : IntegrableOn p (Ioc a b) := hm.intervalIntegrable.1
  refine Integrable.bdd_mul (c := p a) hf hi.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  obtain ⟨hlo, hhi⟩ := hp.mapsTo_Icc (Ioc_subset_Icc_self hu)
  rw [Real.norm_of_nonneg (hp0.trans hlo)]
  exact hhi

theorem bv_integrable {a b : ℝ} {w f : ℝ → ℝ} (hab : a ≤ b)
    (hw : BoundedVariationOn w (Icc a b)) (hf : IntegrableOn f (Ioc a b)) :
    IntegrableOn (fun u => w u * f u) (Ioc a b) := by
  obtain ⟨p, q, hp, hp0, hq, hq0, he⟩ := decreasing_parts hw
  simp only [he, Pi.sub_apply, sub_mul]
  exact (decreasing_mul hab hp hp0 hf).sub (decreasing_mul hab hq hq0 hf)

theorem bv_transfer {α : Type} {l : Filter α} {a b : ℝ} {w : ℝ → ℝ}
    {f : α → ℝ → ℝ} (hab : a ≤ b) (hw : BoundedVariationOn w (Icc a b))
    (hi : ∀ x, IntegrableOn (f x) (Ioc a b))
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, ∀ y ∈ Icc a b,
      |∫ u in Ioc a y, f x u| ≤ ε) :
    Tendsto (fun x => ∫ u in Ioc a b, w u * f x u) l (𝓝 0) := by
  have transfer (p : ℝ → ℝ) (hm : AntitoneOn p (Icc a b)) (hn : 0 ≤ p b) :
      Tendsto (fun x => ∫ u in Ioc a b, p u * f x u) l (𝓝 0) := by
    have segment (x : α) : ∃ y ∈ Icc a b,
        (∫ u in Ioc a b, p u * f x u) = p a * ∫ u in Ioc a y, f x u := by
      obtain ⟨y, hy, he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
        hab hn hm ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hi x))
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hy.1] at he
      exact ⟨y, hy, he⟩
    choose y hy he using segment
    have ht : Tendsto (fun x => ∫ u in Ioc a (y x), f x u) l (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hp (ε/2) (half_pos hε)] with x hx
      rw [Real.dist_eq, sub_zero]
      exact (hx (y x) (hy x)).trans_lt (half_lt_self hε)
    simp_rw [he]
    simpa only [mul_zero] using ht.const_mul (p a)
  obtain ⟨p, q, hpm, hp0, hqm, hq0, he⟩ := decreasing_parts hw
  have ht := (transfer p hpm hp0).sub (transfer q hqm hq0)
  rw [sub_zero] at ht
  refine ht.congr fun x => ?_
  rw [← integral_sub (decreasing_mul hab hpm hp0 (hi x)) (decreasing_mul hab hqm hq0 (hi x))]
  simp only [he, Pi.sub_apply, sub_mul]

end Chan.Cubic
