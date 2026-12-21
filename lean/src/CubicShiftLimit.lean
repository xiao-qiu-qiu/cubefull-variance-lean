import CubicDefs
import CubicBV
import CubicDrift
import Mathlib.Analysis.BoundedVariation

/-!
# The cube-full variance at a finite transition ratio

First insert the fixed profile into the square. Testing the mean against
the product of the weight and the profile removes the cross term. The
same second-moment limit with the absolute weight then controls the cost
of replacing the profile by the actual drift.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace Chan.Cubic

variable {a b v : ℝ}

private lemma profile_bv (ha : 0 < a) (hab : a ≤ b) (v : ℝ) :
    BoundedVariationOn (profile v) (Icc a b) := by
  let A := C₄ * (3/4) * v^((5 : ℝ)/8)
  have hc : BoundedVariationOn (fun _ : ℝ => -A) (Icc a b) :=
    monotoneOn_const.boundedVariationOn (C := |-A|) fun _ _ => le_rfl
  have hm : MonotoneOn (fun u : ℝ => -(u^((-1 : ℝ)/4))) (Icc a b) := by
    intro x hx y _ hxy
    exact neg_le_neg (Real.rpow_le_rpow_of_nonpos (ha.trans_le hx.1) hxy (by norm_num))
  have h := hm.locallyBoundedVariationOn a b (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [inter_self] at h
  change BoundedVariationOn (fun u : ℝ => A * u^((-1 : ℝ)/4)) (Icc a b)
  simpa only [neg_mul_neg] using hc.fun_mul h

private lemma profile_integral (ha : 0 < a) (hv : 0 ≤ v) (w : ℝ → ℝ) :
    (∫ u in Ioc a b, w u * (profile v u)^2) =
      9/16 * C₄^2 * v^((5 : ℝ)/4) * ∫ u in Ioc a b, w u * u^((-1 : ℝ)/2) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [profile, mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hv,
    ← Real.rpow_mul_natCast (ha.trans hu.1).le]
  norm_num
  ring

/-- The square expansion and its integrability for a continuous shift. -/
private lemma shift_square {w f p : ℝ → ℝ} (hab : a ≤ b)
    (hw : BoundedVariationOn w (Icc a b))
    (hi : IntegrableOn f (Ioc a b) ∧ IntegrableOn (fun u => (f u)^2) (Ioc a b))
    (hp : ContinuousOn p (Icc a b)) :
    IntegrableOn (fun u => w u * (f u + p u)^2) (Ioc a b) ∧
    (∫ u in Ioc a b, w u * (f u + p u)^2) =
      (∫ u in Ioc a b, w u * (f u)^2) + 2 * (∫ u in Ioc a b, w u * p u * f u) +
        ∫ u in Ioc a b, w u * (p u)^2 := by
  have h₁ := bv_integrable hab hw hi.2
  have h₂ : IntegrableOn (fun u => w u * p u * f u) (Ioc a b) := by
    simp only [mul_assoc]
    exact bv_integrable hab hw (hi.1.continuousOn_mul_of_subset hp isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self)
  have h₃ := bv_integrable hab hw ((hp.fun_pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have h₁₂ : IntegrableOn (fun u => w u * (f u)^2 + 2 * (w u * p u * f u)) (Ioc a b) :=
    h₁.add (h₂.const_mul 2)
  have he : (fun u => w u * (f u + p u)^2) =
      fun u => w u * (f u)^2 + 2 * (w u * p u * f u) + w u * (p u)^2 := by
    funext u
    ring
  rw [he]
  refine ⟨h₁₂.add h₃, ?_⟩
  rw [integral_add h₁₂ h₃, integral_add h₁ (h₂.const_mul 2), integral_const_mul]

private lemma shift_error (z x p d δ : ℝ) (hd : |d - p| ≤ min 1 δ) :
    |z * (x + d)^2 - z * (x + p)^2| ≤ δ * (|z| * (x + p)^2 + |z| * 2) := by
  obtain ⟨h₁, hδ⟩ := le_min_iff.mp hd
  have hs : |2 * (x + p) + (d - p)| ≤ (x + p)^2 + 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [h₁, sq_abs (x + p), sq_nonneg (|x + p| - 1)]
  calc
    _ = |d - p| * (|z| * |2 * (x + p) + (d - p)|) := by
      rw [← abs_mul, ← abs_mul]
      congr 1
      ring
    _ ≤ δ * (|z| * ((x + p)^2 + 2)) :=
      mul_le_mul hδ (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
        (by positivity) ((abs_nonneg _).trans hδ)
    _ = _ := by ring

/-- The finite-ratio transition formula for an arbitrary real BV weight. -/
theorem shift_limit {α : Type} {l : Filter α} {T H : α → ℝ} {v a b : ℝ}
    {f : α → ℝ → ℝ} (ha : 0 < a) (hab : a < b) (hv : 0 ≤ v)
    (ht : Tendsto T l atTop) (hh : Tendsto H l atTop)
    (hr : Tendsto (fun i => H i / (T i)^((2:ℝ)/5)) l (𝓝 v))
    (hi : ∀ x, IntegrableOn (f x) (Ioc a b) ∧ IntegrableOn (fun u => (f x u)^2) (Ioc a b))
    (hmean : ∀ w : ℝ → ℝ, BoundedVariationOn w (Icc a b) →
      Tendsto (fun x => ∫ u in Ioc a b, w u * f x u) l (𝓝 0))
    (hvar : ∀ w : ℝ → ℝ, BoundedVariationOn w (Icc a b) →
      Tendsto (fun x => ∫ u in Ioc a b, w u * (f x u)^2) l
        (𝓝 (V₃ * ∫ u in Ioc a b, w u)))
    {w : ℝ → ℝ} (hw : BoundedVariationOn w (Icc a b)) :
    Tendsto (fun x => ∫ u in Ioc a b, w u * (f x u + drift (T x) (H x) u)^2) l
      (𝓝 (V₃ * (∫ u in Ioc a b, w u) +
        9/16 * C₄^2 * v^((5:ℝ)/4) * ∫ u in Ioc a b, w u * u^((-1:ℝ)/2))) := by
  have hp : ContinuousOn (profile v) (Icc a b) := by
    unfold profile
    exact continuousOn_const.mul ((continuousOn_id' _).rpow_const fun _ hu =>
      Or.inl (ha.trans_le hu.1).ne')
  have hd (x : α) : ContinuousOn (drift (T x) (H x)) (Icc a b) := by
    apply Continuous.continuousOn
    unfold drift
    fun_prop (disch := positivity)
  have fixed (z : ℝ → ℝ) (hz : BoundedVariationOn z (Icc a b)) :
      Tendsto (fun x => ∫ u in Ioc a b, z u * (f x u + profile v u)^2) l
        (𝓝 (V₃ * (∫ u in Ioc a b, z u) + ∫ u in Ioc a b, z u * (profile v u)^2)) := by
    have hc := hmean (z * profile v) (hz.mul (profile_bv ha hab.le v))
    have h := ((hvar z hz).add (hc.const_mul 2)).add_const
      (∫ u in Ioc a b, z u * (profile v u)^2)
    rw [mul_zero, add_zero] at h
    exact h.congr fun x => (shift_square hab.le hz (hi x) hp).2.symm
  have hmain := fixed w hw
  rw [profile_integral ha hv] at hmain
  have hw' : BoundedVariationOn (fun u => |w u|) (Icc a b) := by
    simpa only [Function.comp_def, Real.norm_eq_abs] using
      lipschitzWith_one_norm.comp_boundedVariationOn hw
  have hc : IntegrableOn (fun u => |w u| * 2) (Ioc a b) :=
    bv_integrable hab.le hw' (integrableOn_const (by simp [Real.volume_Ioc]))
  obtain ⟨M, hM⟩ := ((fixed _ hw').add_const
    (∫ u in Ioc a b, |w u| * 2)).isBoundedUnder_le.eventually_le
  refine hmain.congr_dist ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (|M| + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : δ * M < ε := calc
    _ < δ * (|M| + 1) := mul_lt_mul_of_pos_left
      ((le_abs_self M).trans_lt (lt_add_one _)) hδ
    _ = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hM, drift_uniform ha hab.le hv ht hh hr (min 1 δ)
    (lt_min zero_lt_one hδ)] with x hx hclose
  have hq := (shift_square hab.le hw' (hi x) hp).1
  have hbound : IntegrableOn (fun u => |w u| * (f x u + profile v u)^2 + |w u| * 2)
      (Ioc a b) := hq.add hc
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm,
    ← integral_sub (shift_square hab.le hw (hi x) (hd x)).1 (shift_square hab.le hw (hi x) hp).1]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hbound.const_mul δ) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs]
    exact shift_error _ _ _ _ _ (hclose u (Ioc_subset_Icc_self hu))
  · rw [integral_const_mul, integral_add hq hc]
    exact (mul_le_mul_of_nonneg_left hx hδ.le).trans_lt hsmall

end Chan.Cubic
