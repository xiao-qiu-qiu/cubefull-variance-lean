import CubicLogSum
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Parseval on a fixed interval containing the support

We use the period 256 throughout. The sampling inequality below uses only
upper bounds for finite sums of nonnegative Fourier energies.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate
namespace Chan.Cubic
open Transition Block

def Confined (f : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ c : ℝ, ∀ x, d < |x-c| → f x = 0

private lemma coeff_eq {a b : ℝ} (hp : b-a = 256) (hab : a < b) (f : ℝ → ℝ)
    (hf : ∀ x, x ∉ Ioc a b → f x = 0) (r : ℤ) :
    ‖fourierCoeffOn hab (fun x => (f x : ℂ)) r‖ =
      1/256 * ‖trans (r/256) f‖ := by
  have hchar (x : ℝ) : fourier (-r) (x : AddCircle (b-a)) =
      exponential (-(r/256) * x) := by
    rw [fourier_coe_apply,exponential,hp]
    push_cast
    congr 1
    ring
  have key : (∫ x in a..b, fourier (-r) (x : AddCircle (b-a)) • (f x : ℂ)) =
      trans (-(r/256)) f := by
    rw [intervalIntegral.integral_of_le hab.le]
    simp only [hchar,smul_eq_mul,mul_comm _ (f _ : ℂ)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [hf x hx]
  rw [fourierCoeffOn_eq_integral,key,trans_neg,norm_smul,hp,Real.norm_of_nonneg (by norm_num),
    RCLike.norm_conj]

theorem spectral_bound {f : ℝ → ℝ} {M : ℝ} (hf : Test f) (hc : Confined f 100)
    (hb : ∀ N : ℕ, (∑ n ∈ Finset.range N, ‖trans (n/256) f‖^2) ≤ M) :
    (∫ x, f x ^ 2) ≤ M := by
  obtain ⟨c,hc⟩ := hc
  let a := c - 128
  let b := c + 128
  have hp : b-a = 256 := by unfold a b; ring
  have hab : a < b := by linarith
  have hz (x : ℝ) (hx : x ∉ Ioc a b) : f x = 0 := by
    apply hc
    by_contra! h
    exact hx (by unfold a b; constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2])
  have hm : MemLp (fun x => (f x : ℂ)) 2 (volume.restrict (Ioc a b)) := by
    have h : Measurable (fun x => (f x : ℂ)) := Complex.continuous_ofReal.measurable.comp hf.meas
    apply (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact hf.sq.finite _
  have hs := (hasSum_sq_fourierCoeffOn hab hm).nat_add_neg_add_one.tendsto_sum_nat
  have he : (∫ x in a..b, ‖(f x : ℂ)‖^2) = ∫ x, f x^2 := by
    simp only [intervalIntegral.integral_of_le hab.le,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz x hx])
  rw [he,hp,smul_eq_mul] at hs
  have hM : 0 ≤ M := by simpa using hb 0
  have hu : (256:ℝ)⁻¹ * (∫ x, f x^2) ≤ (1/256)^2 * (M + M) := by
    apply le_of_tendsto' hs
    intro N
    let p := fun n : ℕ => ‖trans (n/256) f‖^2
    have ht : (∑ i ∈ Finset.range N, p (i+1)) ≤ M := by
      have h : (∑ i ∈ Finset.range (N+1), p i) ≤ M := hb _
      rw [Finset.sum_range_succ'] at h
      exact (le_add_of_nonneg_right (show 0 ≤ p 0 from sq_nonneg _)).trans h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (hb N) ht) (sq_nonneg (1/256)))
    rw [mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [coeff_eq hp hab f hz,coeff_eq hp hab f hz]
    simp only [p,Int.cast_natCast,Int.cast_neg,Int.cast_add,Int.cast_one,Nat.cast_add,
      Nat.cast_one,neg_div,trans_neg,RCLike.norm_conj,mul_pow,le_refl]
  linarith

end Chan.Cubic
