import CubicVdC
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Derivatives of the two-term radical phase

Write U = t²². The first derivative has numerator Ax - D and its derivative
has numerator 3D - Ax. Both sign conditions therefore cut out intervals.
On a side where |Ax - D| ≥ A t²⁰ the first derivative test saves a factor
A t⁹ relative to the length of the band.
-/

noncomputable section
open Finset

namespace Chan.Cubic.Radical
open Chan.Transition

def phase (A D x : ℝ) := A * Real.sqrt x + D / Real.sqrt x

def speed (A D x : ℝ) := (A * x - D) / (2 * x * Real.sqrt x)

private def accel (A D x : ℝ) := (3 * D - A * x) / (4 * x ^ 2 * Real.sqrt x)

structure Large (t P A D : ℝ) : Prop where
  one : 1 ≤ P
  scale : 16 * P ≤ t
  pos : 0 < A
  main : A ≤ P * t ^ 5
  correction : |D| ≤ P * t ^ 15

variable {t P A D x : ℝ} {a b : ℕ}

lemma Large.two (h : Large t P A D) : 2 ≤ t := by linarith [h.one, h.scale]

lemma Large.tpos (h : Large t P A D) : 0 < t := by linarith [h.two]

private lemma has_phase (A D : ℝ) (hx : 0 < x) :
    HasDerivAt (phase A D) (speed A D x) x := by
  have hs := Real.hasDerivAt_sqrt hx.ne'
  have hd := (hasDerivAt_const x D).fun_div hs (Real.sqrt_pos.mpr hx).ne'
  unfold phase speed
  convert (hs.const_mul A).fun_add hd using 1
  rw [Real.sq_sqrt hx.le]
  field_simp
  ring

private lemma has_speed (A D : ℝ) (hx : 0 < x) :
    HasDerivAt (speed A D) (accel A D x) x := by
  have hn := (hasDerivAt_const_mul (x := x) A).sub_const D
  have hd := (hasDerivAt_const_mul 2).fun_mul (Real.hasDerivAt_sqrt hx.ne')
  unfold speed accel
  convert hn.fun_div hd (by positivity) using 1
  field_simp
  ring_nf
  rw [Real.sq_sqrt hx.le]
  ring

private lemma denominator (ht : 0 < t) (hx : x ∈ Set.Icc (t ^ 22 / 2) (3 * t ^ 22)) :
    t ^ 33 / 2 ≤ 2 * x * Real.sqrt x ∧ 2 * x * Real.sqrt x ≤ 12 * t ^ 33 := by
  have hp := (show 0 < t ^ 22 / 2 by positivity).trans_le hx.1
  have hl : t ^ 11 / 2 ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hx.1, pow_pos ht 22]
  have hu : Real.sqrt x ≤ 2 * t ^ 11 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by linarith only [hx.2, pow_pos ht 22]⟩
  constructor
  · have hh := mul_le_mul hx.1 hl (by positivity) hp.le
    linarith only [hh]
  · have hh := mul_le_mul hx.2 hu (by positivity) (by positivity)
    linarith only [hh]

private lemma speed_small (h : Large t P A D) (hx : x ∈ Set.Icc (t ^ 22 / 2) (3 * t ^ 22)) :
    |speed A D x| ≤ 1 / 2 := by
  have ht := h.tpos
  have ht1 : 1 ≤ t := by linarith [h.two]
  have hP := zero_lt_one.trans_le h.one
  have hp := (show 0 < t ^ 22 / 2 by positivity).trans_le hx.1
  have ha := mul_le_mul h.main hx.2 hp.le (by positivity)
  have hd := h.correction.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht1 (by decide : 15 ≤ 27)) hP.le)
  have hup : 16 * P ≤ t ^ 6 := h.scale.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ ht1 (by decide : 1 ≤ 6))
  rw [speed, abs_div, abs_of_pos (by positivity : 0 < 2 * x * Real.sqrt x),
    div_le_iff₀ (by positivity)]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (mul_pos h.pos hp)]
  linarith only [ha, hd, (denominator ht hx).1,
    mul_le_mul_of_nonneg_right hup (pow_pos ht 27).le]

private lemma gap_le (h : Large t P A D) (hx : x ∈ Set.Icc (t ^ 22 / 2) (3 * t ^ 22))
    (hgap : A * t ^ 20 ≤ |A * x - D|) : A / (12 * t ^ 13) ≤ |speed A D x| := by
  have ht := h.tpos
  have hp := (show 0 < t ^ 22 / 2 by positivity).trans_le hx.1
  rw [speed, abs_div, abs_of_pos (by positivity : 0 < 2 * x * Real.sqrt x)]
  calc
    _ = A * t ^ 20 / (12 * t ^ 33) := by field_simp
    _ ≤ _ := div_le_div₀ (abs_nonneg _) hgap (by positivity) (denominator ht hx).2

/-- Uniform bound on a piece with fixed signs of both derivative numerators. -/
theorem strip (h : Large t P A D)
    (hsub : Set.Icc (a : ℝ) b ⊆ Set.Icc (t ^ 22 / 2) (3 * t ^ 22))
    (hs : (∀ x ∈ Set.Icc (a : ℝ) b, A * x ≤ D - A * t ^ 20) ∨
          (∀ x ∈ Set.Icc (a : ℝ) b, D + A * t ^ 20 ≤ A * x))
    (hm : (∀ x ∈ Set.Icc (a : ℝ) b, A * x ≤ 3 * D) ∨
          (∀ x ∈ Set.Icc (a : ℝ) b, 3 * D ≤ A * x)) :
    ‖∑ n ∈ Icc a b, exponential (phase A D n)‖ ≤ 1 / (A / (12 * t ^ 13)) := by
  have ht := h.tpos
  have hA := h.pos
  have hx (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) : 0 < x :=
    (show 0 < t ^ 22 / 2 by positivity).trans_le (hsub hx).1
  have hd (x : ℝ) (hi : x ∈ Set.Icc (a : ℝ) b) := has_speed A D (hx x hi)
  have hcont : ContinuousOn (speed A D) (Set.Icc (a : ℝ) b) :=
    fun x hi => (hd x hi).continuousAt.continuousWithinAt
  have hmono : MonotoneOn (speed A D) (Set.Icc (a : ℝ) b) ∨
      AntitoneOn (speed A D) (Set.Icc (a : ℝ) b) := by
    rcases hm with hm | hm
    · refine Or.inl (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont
        (fun x hi => (hd x (interior_subset hi)).hasDerivWithinAt) ?_)
      intro x hi
      exact div_nonneg (sub_nonneg.mpr (hm x (interior_subset hi))) (by positivity)
    · refine Or.inr (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hcont
        (fun x hi => (hd x (interior_subset hi)).hasDerivWithinAt) ?_)
      intro x hi
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm x (interior_subset hi)))
        (by positivity)
  have hf (x : ℝ) (hi : x ∈ Set.Icc (a : ℝ) b) := has_phase A D (hx x hi)
  rcases hs with hs | hs
  · refine vdc_first (k := -1) (by positivity) hf hmono ?_
    intro x hi
    have hx' := hx x hi
    have hn : A * x - D ≤ -(A * t ^ 20) := by linarith only [hs x hi]
    have hv : speed A D x ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hn.trans (neg_nonpos.mpr (by positivity))) (by positivity)
    have hg := gap_le h (hsub hi) (by linarith only [hn, neg_le_abs (A * x - D)])
    have hu := speed_small h (hsub hi)
    rw [abs_of_nonpos hv] at hg hu
    push_cast
    constructor <;> linarith only [hg, hu]
  · refine vdc_first (k := 0) (by positivity) hf hmono ?_
    intro x hi
    have hx' := hx x hi
    have hn : A * t ^ 20 ≤ A * x - D := by linarith only [hs x hi]
    have hv : 0 ≤ speed A D x := div_nonneg (le_trans (by positivity) hn) (by positivity)
    have hg := gap_le h (hsub hi) (hn.trans (le_abs_self _))
    have hu := speed_small h (hsub hi)
    rw [abs_of_nonneg hv] at hg hu
    push_cast
    constructor <;> linarith only [hg, hu]

end Chan.Cubic.Radical
