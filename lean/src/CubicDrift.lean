import CubicDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Deterministic drift at the cube-full transition

The mean value theorem identifies the normalized increment with the
limiting profile at a point within H/T of the original height coordinate.
Uniform continuity on a compact rectangle includes the zero-amplitude case.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace Chan.Cubic

def drift (T H u : ℝ) : ℝ :=
  C₄ * ((T*u + H)^((3:ℝ)/4) - (T*u)^((3:ℝ)/4)) / H^((3:ℝ)/8)

def profile (v u : ℝ) : ℝ :=
  C₄ * (3/4) * v^((5:ℝ)/8) * u^((-1:ℝ)/4)

private lemma drift_mean_value {T H u : ℝ} (ht : 0 < T) (hh : 0 < H) (hu : 0 < u) :
    ∃ w ∈ Icc u (u + H / T), drift T H u = profile (H / T ^ ((2 : ℝ) / 5)) w := by
  let f (x : ℝ) := x ^ ((3 : ℝ) / 4)
  let f' (x : ℝ) := 3 / 4 * x ^ ((-1 : ℝ) / 4)
  have hd (x : ℝ) (hx : x ∈ Icc (T * u) (T * u + H)) : HasDerivAt f (f' x) x := by
    have hx' := (mul_pos ht hu).trans_le hx.1
    have h := Real.hasDerivAt_rpow_const (x := x) (p := (3 : ℝ) / 4) (.inl hx'.ne')
    rw [show (3 : ℝ) / 4 - 1 = -1 / 4 by norm_num] at h
    exact h
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_of_pos_right (T * u) hh)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Ioo_subset_Icc_self hy))
  let w := x / T
  have hw : u ≤ w := (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact hx.1.le)
  have hw' : w ≤ u + H / T := by
    rw [show u + H / T = (T * u + H) / T by rw [add_div, mul_div_cancel_left₀ _ ht.ne']]
    exact div_le_div_of_nonneg_right hx.2.le ht.le
  refine ⟨w, ⟨hw, hw'⟩, ?_⟩
  rw [add_sub_cancel_left] at he
  have hinc : f (T * u + H) - f (T * u) = 3 / 4 * (T * w) ^ ((-1 : ℝ) / 4) * H := by
    rw [show T * w = x from mul_div_cancel₀ x ht.ne']
    exact (div_eq_iff hh.ne').mp he.symm
  have hpow : H / H ^ ((3 : ℝ) / 8) = H ^ ((5 : ℝ) / 8) := by
    rw [div_eq_iff (by positivity), ← Real.rpow_add hh]
    norm_num
  change C₄ * (f (T * u + H) - f (T * u)) / H ^ ((3 : ℝ) / 8) = _
  rw [hinc, Real.mul_rpow ht.le (hu.le.trans hw), mul_div_assoc,
    mul_div_assoc, hpow, profile, Real.div_rpow hh.le (by positivity),
    ← Real.rpow_mul ht.le, show (2 : ℝ) / 5 * (5 / 8) = 1 / 4 by norm_num,
    show (-1 : ℝ) / 4 = -(1 / 4) by ring, Real.rpow_neg ht.le]
  ring

private lemma drift_step_zero {α : Type} {l : Filter α} {T H : α → ℝ} {v : ℝ}
    (ht : Tendsto T l atTop)
    (hr : Tendsto (fun i => H i / (T i)^((2:ℝ)/5)) l (𝓝 v)) :
    Tendsto (fun i => H i / T i) l (𝓝 0) := by
  have hg := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp ht
  refine (hr.div_atTop hg).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply, div_div, ← Real.rpow_add hi,
    show (2 : ℝ) / 5 + 3 / 5 = 1 by norm_num, Real.rpow_one]

theorem drift_uniform {α : Type} {l : Filter α} {T H : α → ℝ} {v a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hv : 0 ≤ v) (ht : Tendsto T l atTop)
    (hh : Tendsto H l atTop)
    (hr : Tendsto (fun i => H i / (T i)^((2:ℝ)/5)) l (𝓝 v)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ u ∈ Icc a b,
      |drift (T i) (H i) u - profile v u| ≤ ε := by
  let S := Icc (0 : ℝ) (v + 1) ×ˢ Icc a (2 * b)
  have hcompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun p : ℝ × ℝ => profile p.1 p.2) S := by
    unfold profile
    exact (continuousOn_const.mul
      (continuous_fst.continuousOn.rpow_const (fun _ _ => Or.inr (by norm_num)))).mul
        (continuous_snd.continuousOn.rpow_const (fun _ hp => Or.inl (ha.trans_le hp.2.1).ne'))
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hc) ε hε
  have hb := ha.trans_le hab
  have hstep := drift_step_zero ht hr
  filter_upwards [ht.eventually (eventually_gt_atTop 0), hh.eventually (eventually_gt_atTop 0),
    hr.eventually_lt_const (by linarith : v < v + 1), Metric.tendsto_nhds.mp hr δ hδ,
    hstep.eventually_lt_const (lt_min hb hδ)] with i ht' hh' hr' hd hs
  intro u hu
  obtain ⟨w, hw, he⟩ := drift_mean_value ht' hh' (ha.trans_le hu.1)
  obtain ⟨hsb, hsδ⟩ := lt_min_iff.mp hs
  have hx : (H i / (T i) ^ ((2 : ℝ) / 5), w) ∈ S :=
    ⟨⟨by positivity, hr'.le⟩, hu.1.trans hw.1, by linarith only [hw.2, hu.2, hsb]⟩
  have hy : (v, u) ∈ S := ⟨⟨hv, by linarith⟩, hu.1, by linarith [hu.2]⟩
  rw [he, ← Real.dist_eq]
  refine (hclose _ hx _ hy ?_).le
  rw [Prod.dist_eq]
  refine max_lt hd ?_
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw.1)]
  linarith only [hw.2, hsδ]

theorem drift_range {α : Type} {l : Filter α} {T H : α → ℝ} {v : ℝ}
    (ht : Tendsto T l atTop)
    (hr : Tendsto (fun i => H i / (T i)^((2:ℝ)/5)) l (𝓝 v)) :
    ∀ᶠ i in l, H i ≤ (T i)^((7:ℝ)/16-1/100) := by
  have hg := (tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 7 / 16 - 1 / 100 - 2 / 5)).comp ht
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    hr.eventually_lt_const (by linarith : v < v + 1),
    hg.eventually (eventually_ge_atTop (v + 1))] with i hi hhi hgi
  have h : H i / T i ^ ((2 : ℝ) / 5) ≤ T i ^ ((7 : ℝ) / 16 - 1 / 100 - 2 / 5) :=
    hhi.le.trans hgi
  rw [div_le_iff₀ (by positivity), ← Real.rpow_add hi, sub_add_cancel] at h
  exact h

end Chan.Cubic
