import ChanDefs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Translation by a discrepancy on a finite interval

The reflected translation is the adjoint for the real integral pairing.
Commuting the two translations between adjoint steps avoids any formal
expansion of a fourfold signed measure.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
open MeasureTheory Set Filter
namespace Chan.Block

/-- A measurable function with an everywhere bound, including at the atoms. -/
structure Test {X : Type} [MeasurableSpace X] (f : X → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

namespace Test
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f g : X → ℝ}

lemma comp (h : Test f) {p : Y → X} (hp : Measurable p) : Test (fun y => f (p y)) := by
  obtain ⟨C, hC⟩ := h.bdd
  exact ⟨h.meas.comp hp, C, fun y => hC (p y)⟩

lemma sub (hf : Test f) (hg : Test g) : Test (fun x => f x - g x) := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨E, hE⟩ := hg.bdd
  exact ⟨hf.meas.sub hg.meas, C + E, fun x =>
    (norm_sub_le _ _).trans (add_le_add (hC x) (hE x))⟩

lemma sq (h : Test f) : Test (fun x => f x ^ 2) := by
  obtain ⟨C, hC⟩ := h.bdd
  refine ⟨h.meas.pow_const 2, C^2, fun x => ?_⟩
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC x) _

lemma finite (h : Test f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := h.bdd
  exact Integrable.of_bound h.meas.aestronglyMeasurable C (Eventually.of_forall hC)

lemma mul_left {μ : Measure X} (hg : Test g) (hf : Integrable f μ) :
    Integrable (fun x => f x * g x) μ := by
  obtain ⟨C, hC⟩ := hg.bdd
  exact hf.mul_bdd hg.meas.aestronglyMeasurable (Eventually.of_forall hC)

lemma sq_int {μ : Measure X} (h : Test f) (hi : Integrable f μ) :
    Integrable (fun x => f x ^ 2) μ := by
  simpa only [pow_two] using h.mul_left hi

end Test

lemma D_congr {a b : ℝ} (ha : 0 ≤ a) {f g : ℝ → ℝ} (h : EqOn f g (Ioc a b)) :
    D a b f = D a b g := by
  unfold D
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hn'.1)
    exact h ⟨(Nat.floor_lt ha).mp hn'.1, (Nat.le_floor_iff' hn0).mp hn'.2⟩
  · exact setIntegral_congr_fun measurableSet_Ioc h

lemma D_sub (a b : ℝ) {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) :
    D a b (fun x => f x - g x) = D a b f - D a b g := by
  unfold D
  rw [Finset.sum_sub_distrib, integral_sub (hf.finite _) (hg.finite _)]
  ring

lemma integral_D {μ : Measure ℝ} [SFinite μ] (a b : ℝ) (f : ℝ → ℝ → ℝ)
    (hi : ∀ u, Integrable (f u) μ)
    (hp : Integrable (Function.uncurry f) ((volume.restrict (Ioc a b)).prod μ)) :
    (∫ x, D a b (fun u => f u x) ∂μ) = D a b (fun u => ∫ x, f u x ∂μ) := by
  let N := Finset.Ioc ⌊a⌋₊ ⌊b⌋₊
  have hs : ∀ n ∈ N, Integrable (fun x => f n x) μ := fun n _ => hi n
  have hfi : Integrable (fun x => ∫ u in Ioc a b, f u x) μ := hp.integral_prod_right
  unfold D
  refine (integral_sub (integrable_finsetSum N hs) hfi).trans ?_
  exact congrArg₂ (· - ·) (integral_finsetSum N hs) (integral_integral_swap hp).symm

lemma D_comm (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (h : Test (Function.uncurry f)) :
    D a b (fun u => D c d (f u)) = D c d (fun v => D a b (fun u => f u v)) := by
  have hp := h.finite ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))
  have hl : ∀ u, Integrable (f u) (volume.restrict (Ioc c d)) :=
    fun u => (h.comp (measurable_const.prodMk measurable_id)).finite _
  have hr : ∀ v, Integrable (fun u => f u v) (volume.restrict (Ioc a b)) :=
    fun v => (h.comp (measurable_id.prodMk measurable_const)).finite _
  have h1 := integral_D a b f hl hp
  have h2 := integral_D c d (fun v u => f u v) hr hp.swap
  unfold D at h1 h2 ⊢
  rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm,
    integral_integral_swap hp]
  ring

/-- The locations can be arbitrary measurable real functions. -/
structure Axis where
  lo : ℝ
  hi : ℝ
  loc : ℝ → ℝ
  meas : Measurable loc

namespace Axis

def rev (A : Axis) : Axis := ⟨A.lo, A.hi, fun u => -(A.loc u), A.meas.neg⟩

def op (A : Axis) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  D A.lo A.hi (fun u => f (x + A.loc u))

variable (A B : Axis) {f g : ℝ → ℝ}

lemma test (hf : Test f) : Test (A.op f) := by
  obtain ⟨C, hC⟩ := hf.bdd
  let N := Finset.Ioc ⌊A.lo⌋₊ ⌊A.hi⌋₊
  let μ := volume.restrict (Ioc A.lo A.hi)
  have hm : Measurable (Function.uncurry fun x u => f (x + A.loc u)) :=
    hf.meas.comp (measurable_fst.add (A.meas.comp measurable_snd))
  constructor
  · unfold op D
    apply Measurable.sub
    · exact Finset.measurable_fun_sum N
        (fun n _ => hf.meas.comp (measurable_id.add measurable_const))
    · exact (hm.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  · refine ⟨N.card • C + C * μ.real univ, fun x => ?_⟩
    unfold op D
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_sum_le N _).trans (Finset.sum_le_card_nsmul N _ C (fun n _ => hC _))
    · exact norm_integral_le_of_norm_le_const (Eventually.of_forall (fun u => hC _))

lemma comm (hf : Test f) : A.op (B.op f) = B.op (A.op f) := by
  funext x
  unfold op
  rw [D_comm A.lo A.hi B.lo B.hi (fun u v => f (x + A.loc u + B.loc v))
    (hf.comp ((measurable_const.add (A.meas.comp measurable_fst)).add
      (B.meas.comp measurable_snd)))]
  simp only [add_right_comm x]

lemma diff (hf : Test f) (s x : ℝ) :
    A.op f (x+s) - A.op f x = A.op (fun z => f (z+s) - f z) x := by
  unfold op
  have ht (y : ℝ) : Test (fun u => f (y + A.loc u)) :=
    hf.comp (measurable_const.add A.meas)
  rw [← D_sub _ _ (ht (x+s)) (ht x)]
  simp only [add_right_comm x]

lemma shifted_integrable (hf : Test f) (hi : Integrable f) :
    Integrable (Function.uncurry fun u x => f (x + A.loc u))
      ((volume.restrict (Ioc A.lo A.hi)).prod volume) := by
  have hm : Measurable (Function.uncurry fun u x => f (x + A.loc u)) :=
    hf.meas.comp (measurable_snd.add (A.meas.comp measurable_fst))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (fun u => hi.comp_add_right (A.loc u)), ?_⟩
  simp only [Function.uncurry_apply_pair]
  simp_rw [integral_add_right_eq_self (fun x => ‖f x‖)]
  exact integrable_const _

lemma op_int (hf : Test f) (hi : Integrable f) : Integrable (A.op f) := by
  let N := Finset.Ioc ⌊A.lo⌋₊ ⌊A.hi⌋₊
  have hs : ∀ n ∈ N, Integrable (fun x => f (x + A.loc n)) := fun n _ =>
    hi.comp_add_right (A.loc n)
  have hi' : Integrable (fun x => ∫ u in Ioc A.lo A.hi, f (x + A.loc u)) :=
    (A.shifted_integrable hf hi).integral_prod_right
  exact (integrable_finsetSum N hs).sub hi'

lemma adjoint (hf : Test f) (hi : Integrable f) (hg : Test g) :
    (∫ x, A.rev.op f x * g x) = ∫ x, f x * A.op g x := by
  have hl := (hg.comp (measurable_snd (α := ℝ))).mul_left (A.rev.shifted_integrable hf hi)
  have hr := (hg.comp (measurable_snd.add (A.meas.comp measurable_fst))).mul_left
    (hi.comp_snd (volume.restrict (Ioc A.lo A.hi)))
  have heq (u : ℝ) : (∫ x, f (x + -(A.loc u)) * g x) = ∫ x, f x * g (x + A.loc u) := by
    simpa only [add_neg_cancel_right] using
      (integral_add_right_eq_self (fun x => f (x + -(A.loc u)) * g x) (A.loc u)
        (μ := volume)).symm
  calc
    _ = ∫ x, D A.lo A.hi (fun u => f (x + -(A.loc u)) * g x) := by
      simp only [op, rev, D, sub_mul, Finset.sum_mul, integral_mul_const]
    _ = D A.lo A.hi (fun u => ∫ x, f (x + -(A.loc u)) * g x) :=
      integral_D _ _ _ (fun u => hg.mul_left (hi.comp_add_right _)) hl
    _ = D A.lo A.hi (fun u => ∫ x, f x * g (x + A.loc u)) := by simp_rw [heq]
    _ = ∫ x, D A.lo A.hi (fun u => f x * g (x + A.loc u)) :=
      (integral_D _ _ _ (fun u => (hg.comp (measurable_id.add measurable_const)).mul_left hi)
        hr).symm
    _ = _ := by simp only [op, D, mul_sub, Finset.mul_sum, integral_const_mul]

lemma mixed_square (hf : Test f) (hi : Integrable f) :
    (∫ x, (A.rev.op (B.rev.op f) x)^2) =
      ∫ x, A.op (A.rev.op f) x * B.op (B.rev.op f) x := by
  have ha := A.rev.test hf
  have hb := B.rev.test hf
  calc
    _ = ∫ x, A.rev.op (B.rev.op f) x * B.rev.op (A.rev.op f) x := by
      simp only [pow_two, A.rev.comm B.rev hf]
    _ = ∫ x, B.rev.op f x * A.op (B.rev.op (A.rev.op f)) x :=
      A.adjoint hb (B.rev.op_int hf hi) (B.rev.test ha)
    _ = ∫ x, B.rev.op (A.op (A.rev.op f)) x * B.rev.op f x := by
      rw [A.comm B.rev ha]
      exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
    _ = _ := B.adjoint (A.test ha) (A.op_int ha (A.rev.op_int hf hi)) hb

end Axis
end Chan.Block
