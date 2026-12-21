import ChanBlockOps
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Pullback of a short additive increment on the logarithmic axis
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
open MeasureTheory Set Filter
namespace Chan.Block

lemma sqrt_two_le : Real.sqrt 2 ≤ 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

lemma log_pull {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (hcT : c ≤ T)
    {f : ℝ → ℝ} (hf : Test f) (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) :
    (∫ t in Ioc T (T*Real.sqrt 2), f (Real.log (t+c))) ≤ 3*T * ∫ x, f x := by
  let S := Ioc T (T*Real.sqrt 2)
  let p (t : ℝ) := Real.log (t+c)
  let d (t : ℝ) := 1 / (t+c)
  have hpos (t : ℝ) (ht : t ∈ S) : 0 < t+c := add_pos_of_pos_of_nonneg (hT.trans ht.1) hc
  have hd : ∀ t ∈ S, HasDerivWithinAt p (d t) S t := by
    intro t ht
    exact (((hasDerivAt_id' t).add_const c).log (hpos t ht).ne').hasDerivWithinAt
  have hp : InjOn p S := by
    intro x hx y hy he
    exact add_right_cancel (Real.log_injOn_pos (hpos x hx) (hpos y hy) he)
  have hi' := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioc hd hp f).mp hi.integrableOn
  have hj : IntegrableOn (fun t => f (p t)) S :=
    (hf.comp ((measurable_id.add measurable_const).log)).finite _
  calc
    _ ≤ ∫ t in S, (3*T) * (|d t| • f (p t)) := by
      refine setIntegral_mono_on hj (hi'.const_mul _) measurableSet_Ioc ?_
      intro t ht
      have htc := hpos t ht
      have hle : t+c ≤ 3*T := by
        linarith [ht.2, mul_le_mul_of_nonneg_left sqrt_two_le hT.le]
      have hge : 1 ≤ 3*T*|d t| := by
        dsimp [d]
        rw [abs_of_pos (by positivity), mul_one_div, le_div_iff₀ htc]
        simpa using hle
      rw [smul_eq_mul, ← mul_assoc]
      exact le_mul_of_one_le_left (hn _) hge
    _ = 3*T * ∫ y in p '' S, f y := by
      rw [integral_const_mul, integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioc hd hp f]
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
      (Eventually.of_forall hn)) (by positivity)

def move (G : ℝ → ℝ) (x s : ℝ) : ℝ := (G (x+s) - G x)^2

lemma move_test {G : ℝ → ℝ} (hG : Test G) {X : Type} [MeasurableSpace X]
    {p q : X → ℝ} (hp : Measurable p) (hq : Measurable q) :
    Test (fun z => move G (p z) (q z)) :=
  ((hG.comp (hp.add hq)).sub (hG.comp hp)).sq

lemma translated_segment {h d : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hdh : d ≤ h)
    {f : ℝ → ℝ} (hf : Test f) (hn : ∀ u, 0 ≤ f u) :
    (∫ u in Ioc (0:ℝ) h, f (u+d)) ≤ ∫ u in Ioc (0:ℝ) (2*h), f u := by
  have hsub : Ioc (0+d) (h+d) ⊆ Ioc (0:ℝ) (2*h) :=
    Ioc_subset_Ioc (by linarith) (by linarith)
  rw [← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_mono_set (hf.finite _) (Eventually.of_forall hn)
    (Eventually.of_forall fun _ hx => hsub hx)

/-- Average over the segment starting at the upper endpoint. -/
lemma bridge {G : ℝ → ℝ} (hG : Test G) {h a b : ℝ} (hh : 0 < h)
    (hab : a ≤ b) (hba : b ≤ a+h) :
    h * (G b - G a)^2 ≤
      2 * (∫ s in Ioc (0:ℝ) (2*h), move G a s) +
      2 * (∫ s in Ioc (0:ℝ) (2*h), move G b s) := by
  have hm (x : ℝ) : Test (move G x) :=
    move_test hG (measurable_const (a := x)) measurable_id
  let d := b - a
  have hd : 0 ≤ d := sub_nonneg.mpr hab
  have hdh : d ≤ h := by dsimp [d]; linarith
  have ha : IntegrableOn (fun u => move G a (u+d)) (Ioc 0 h) :=
    ((hm a).comp (measurable_id.add measurable_const)).finite _
  have hb : IntegrableOn (move G b) (Ioc 0 h) := (hm b).finite _
  calc
    _ = ∫ _ in Ioc (0:ℝ) h, (G b - G a)^2 := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hh.le, sub_zero, smul_eq_mul]
    _ ≤ ∫ u in Ioc (0:ℝ) h, 2 * move G a (u+d) + 2 * move G b u := by
      refine integral_mono (integrable_const _) ((ha.const_mul _).add (hb.const_mul _)) ?_
      intro u
      have he : a + (u+d) = b+u := by dsimp [d]; ring
      dsimp [move]
      rw [he]
      nlinarith only [sq_nonneg (2 * G (b+u) - G a - G b)]
    _ = 2 * (∫ u in Ioc (0:ℝ) h, move G a (u+d)) +
        2 * (∫ u in Ioc (0:ℝ) h, move G b u) := by
      rw [integral_add (ha.const_mul _) (hb.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      have hl := translated_segment hh hd hdh (hm a) (fun _ => sq_nonneg _)
      have hr := translated_segment hh le_rfl hh.le (hm b) (fun _ => sq_nonneg _)
      simp only [add_zero] at hr
      exact add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num))
        (mul_le_mul_of_nonneg_left hr (by norm_num))

def averaged (G : ℝ → ℝ) (h c t : ℝ) : ℝ :=
  ∫ s in Ioc (0:ℝ) (2*h), move G (Real.log (t+c)) s

lemma averaged_le {G : ℝ → ℝ} (hG : Test G) {h T c M : ℝ}
    (hh : 0 < h) (hT : 0 < T) (hc : 0 ≤ c) (hcT : c ≤ T)
    (hbound : ∀ s ∈ Ioc 0 (2*h), Integrable (fun x => move G x s) ∧
      (∫ x, move G x s) ≤ M) :
    IntegrableOn (averaged G h c) (Ioc T (T*Real.sqrt 2)) ∧
    (∫ t in Ioc T (T*Real.sqrt 2), averaged G h c t) ≤ (2*h) * (3*T*M) := by
  let S := Ioc T (T*Real.sqrt 2)
  let U := Ioc (0:ℝ) (2*h)
  let f (t s : ℝ) := move G (Real.log (t+c)) s
  have hm : Test (Function.uncurry f) :=
    move_test hG ((measurable_fst.add measurable_const).log) measurable_snd
  have hi := hm.finite ((volume.restrict S).prod (volume.restrict U))
  refine ⟨hi.integral_prod_left, ?_⟩
  calc
    _ = ∫ s in U, ∫ t in S, f t s := integral_integral_swap hi
    _ ≤ ∫ _ in U, 3*T*M := by
      refine setIntegral_mono_on hi.integral_prod_right (integrable_const _)
        measurableSet_Ioc ?_
      intro s hs
      have htest : Test (fun x => move G x s) := move_test hG measurable_id measurable_const
      exact (log_pull hT hc hcT htest (hbound s hs).1 (fun _ => sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hbound s hs).2 (by positivity))
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (show 0 ≤ 2*h by positivity),
        sub_zero, smul_eq_mul]

/-- A uniform bound for the squared norm of fixed displacements transfers to the
real variable increment, including its original sampling weight. -/
lemma moving_bound {G : ℝ → ℝ} (hG : Test G) {H T M : ℝ} (hT : 0 < T)
    (hH : 0 < H) (hHT : H ≤ T)
    (hbound : ∀ s ∈ Ioc 0 (2*(H/T)), Integrable (fun x => move G x s) ∧
      (∫ x, move G x s) ≤ M) :
    energy T (fun t => G (Real.log (t+H)) - G (Real.log t)) ≤ 96*M := by
  let h := H/T
  let S := Ioc T (T*Real.sqrt 2)
  have hh : 0 < h := div_pos hH hT
  obtain ⟨h0, h0le⟩ := averaged_le hG hh hT le_rfl hT.le hbound
  obtain ⟨h1, h1le⟩ := averaged_le hG hh hT hH.le hHT hbound
  let f (t : ℝ) := G (Real.log (t+H)) - G (Real.log t)
  have hf : Test f :=
    (hG.comp ((measurable_id.add measurable_const).log)).sub (hG.comp Real.measurable_log)
  have ht : IntegrableOn (fun t => 2*t) S :=
    (continuous_const.mul continuous_id').integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hfi := hf.sq.mul_left ht
  unfold energy
  apply (div_le_iff₀ (sq_pos_of_pos hT)).mpr
  apply le_of_mul_le_mul_left _ hh
  calc
    _ = ∫ t in S, h * (2*t*(f t)^2) := (integral_const_mul _ _).symm
    _ ≤ ∫ t in S, 8*T * averaged G h 0 t + 8*T * averaged G h H t := by
      refine setIntegral_mono_on (hfi.const_mul h)
        ((h0.const_mul _).add (h1.const_mul _)) measurableSet_Ioc ?_
      intro t ht'
      have ht0 := hT.trans ht'.1
      have ht2 : t ≤ 2*T := by
        linarith [ht'.2, mul_le_mul_of_nonneg_left sqrt_two_le hT.le]
      have hlog : Real.log (t+H) ≤ Real.log t + h := by
        have hdiv : (t+H)/t ≤ 1+h := by
          rw [add_div, div_self ht0.ne']
          exact add_le_add le_rfl (div_le_div_of_nonneg_left hH.le hT ht'.1.le)
        have hle := Real.log_le_sub_one_of_pos (div_pos (add_pos ht0 hH) ht0)
        rw [Real.log_div (by positivity) ht0.ne'] at hle
        linarith
      have hi := bridge hG hh (Real.log_le_log ht0 (le_add_of_nonneg_right hH.le)) hlog
      have hi' : h * (f t)^2 ≤ 2 * averaged G h 0 t + 2 * averaged G h H t := by
        simpa only [averaged, add_zero] using hi
      calc
        _ = (2*t) * (h * (f t)^2) := by ring
        _ ≤ (4*T) * (h * (f t)^2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (4*T) * (2 * averaged G h 0 t + 2 * averaged G h H t) :=
          mul_le_mul_of_nonneg_left hi' (by positivity)
        _ = _ := by ring
    _ = 8*T * (∫ t in S, averaged G h 0 t) +
        8*T * (∫ t in S, averaged G h H t) := by
      rw [integral_add (h0.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 8*T * (2*h * (3*T*M)) + 8*T * (2*h * (3*T*M)) :=
      add_le_add (mul_le_mul_of_nonneg_left h0le (by positivity))
        (mul_le_mul_of_nonneg_left h1le (by positivity))
    _ = _ := by ring

end Chan.Block
