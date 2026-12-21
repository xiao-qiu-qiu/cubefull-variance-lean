import TransFresnelCells
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Phase conventions and control of an approximate primitive -/

noncomputable section
open Set MeasureTheory Chan.Transition
open scoped Real ComplexConjugate
namespace Chan.Cubic

structure Curved (a b L lam K : ℝ) (f p q : ℝ → ℝ) : Prop where
  hab : a ≤ b
  hL : 1 ≤ L
  hlam : 0 < lam
  hK : 1 ≤ K
  length : b - a ≤ K * L
  scale : 1 / K ≤ lam * L
  deriv : ∀ x ∈ Set.Icc a b, HasDerivAt f (p x) x
  deriv2 : ∀ x ∈ Set.Icc a b, HasDerivAt p (q x) x
  lower : ∀ x ∈ Set.Icc a b, lam ≤ q x
  upper : ∀ x ∈ Set.Icc a b, q x ≤ K * lam
  lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
    |q x - q y| ≤ K * lam / L * |x - y|

def root (a b : ℝ) (p : ℝ → ℝ) (k : ℤ) : ℝ :=
  Function.invFunOn p (Set.Icc a b) (k : ℝ)

namespace Osc

def tau : ℂ := 2 * (π : ℂ) * Complex.I

lemma tau_big : 1 ≤ ‖tau‖ := by
  rw [tau, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  norm_num
  linarith [Real.two_le_pi]

lemma tau_ne : tau ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le tau_big)

lemma exp_add (u v : ℝ) : exponential (u + v) = exponential u * exponential v := by
  unfold exponential
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma exp_neg (u : ℝ) : exponential (-u) = conj (exponential u) := by
  unfold exponential
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  congr 1
  ring

lemma exp_int (n : ℤ) : exponential n = 1 := by
  unfold exponential
  rw [Complex.ofReal_intCast, show 2 * (π : ℂ) * n * Complex.I =
    n * (2 * π * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]

lemma exp_deriv {f : ℝ → ℝ} {p x : ℝ} (hf : HasDerivAt f p x) :
    HasDerivAt (fun y => exponential (f y)) (exponential (f x) * tau * p) x := by
  have ht := ((hf.ofReal_comp.const_mul (2 * (π : ℂ))).mul_const Complex.I).cexp
  convert ht using 1
  · rfl
  · unfold exponential tau
    ring

lemma phase_cont {a b : ℝ} {f p : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (p x) x) :
    ContinuousOn (fun x => exponential (f x)) (Icc a b) :=
  fun x hx => (exp_deriv (hf x hx)).continuousAt.continuousWithinAt

lemma phase_int {a b : ℝ} {f p : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (p x) x) :
    IntervalIntegrable (fun x => exponential (f x)) volume a b :=
  (phase_cont hf).intervalIntegrable_of_Icc hab

lemma phase_trivial (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ x in a..b, exponential (f x)‖ ≤ b - a := by
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 1) (fun x _ => (Fresnel.phase_norm (f x)).le)).trans_eq
      (by rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hab)])

lemma integral_deriv {g : ℝ → ℂ} (hg : Continuous g) (a b : ℝ) :
    HasDerivAt (fun u => ∫ x in a..u, g x) (g b) b :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

/-- Compare a primitive of g with F by integrating an error majorant B'. -/
lemma compare {a b : ℝ} (hab : a ≤ b) (g F : ℝ → ℂ) (B : ℝ → ℝ)
    (hg : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Icc a b, ∃ u : ℂ, ∃ v : ℝ,
      HasDerivAt F u x ∧ HasDerivAt B v x ∧ ‖g x - u‖ ≤ v) :
    ‖(∫ x in a..b, g x) - (F b - F a)‖ ≤ B b - B a := by
  let c (x : ℝ) := max a (min b x)
  have hc : ∀ x, c x ∈ Icc a b :=
    fun _ => ⟨le_max_left .., max_le hab (min_le_left ..)⟩
  have hg' : Continuous (fun x => g (c x)) :=
    hg.comp_continuous (by unfold c; fun_prop) hc
  have he (x : ℝ) (hx : x ∈ Icc a b) : c x = x :=
    (congrArg (max a) (min_eq_right hx.2)).trans (max_eq_right hx.1)
  let E (t : ℝ) := (∫ x in a..t, g (c x)) - (F t - F a)
  let D (t : ℝ) := B t - B a
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt E (g x - deriv F x) x ∧ HasDerivAt D (deriv B x) x ∧
      ‖g x - deriv F x‖ ≤ deriv B x := by
    obtain ⟨u, v, hf, hb, huv⟩ := h x hx
    rw [hf.deriv, hb.deriv]
    have hi := integral_deriv hg' a x
    rw [he x hx] at hi
    exact ⟨hi.sub (hf.sub_const _), hb.sub_const _, huv⟩
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := E) (B := D) (f' := fun x => g x - deriv F x) (B' := deriv B)
    (a := a) (b := b)
    (fun x hx => (hd x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).1.hasDerivWithinAt)
    (by simp [E, D])
    (fun x hx => (hd x hx).2.1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).2.1.hasDerivWithinAt)
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).2.2) (right_mem_Icc.mpr hab)
  rw [intervalIntegral.integral_congr (g := fun x => g (c x)) (by
    rw [uIcc_of_le hab]
    exact fun x hx => congrArg g (he x hx).symm)]
  exact hbound

end Osc
end Chan.Cubic
