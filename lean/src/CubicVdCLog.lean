import CubicVdC
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponential sums with logarithmic phase

The bounds are uniform over all lattice intervals in [cL, CL]. The second
derivative bound is also uniform in the coefficient of a linear term.
-/

noncomputable section
open Finset

namespace Chan.Cubic
open Chan.Transition

variable {a b : ℕ} {c C ξ L r : ℝ}

private lemma log_deriv (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => t * Real.log y) (t / x) x := by
  rw [div_eq_mul_inv]
  exact (Real.hasDerivAt_log hx.ne').const_mul t

/-- In the low frequency range the logarithmic derivative stays in the bottom
half of the unit strip. The bound holds for every positive real frequency. -/
theorem vdc_log_first (hc : 0 < c) (hcC : c ≤ C) (hξ : 0 < ξ) (hL : 0 < L) (hr : 0 < r)
    (ha : c * L ≤ (a : ℝ)) (hb : (b : ℝ) ≤ C * L) (hsmall : r ≤ c / (2 * ξ) * L) :
    ‖∑ n ∈ Icc a b, exponential (ξ * r * Real.log n)‖ ≤ (C / ξ) * (L / r) := by
  have hC := hc.trans_le hcC
  have hx (x : ℝ) (h : x ∈ Set.Icc (a : ℝ) b) : 0 < x :=
    (mul_pos hc hL).trans_le (ha.trans h.1)
  have ht : ξ * r ≤ c * L / 2 := by
    refine (mul_le_mul_of_nonneg_left hsmall hξ.le).trans_eq ?_
    field_simp
  calc
    _ ≤ 1 / (ξ * r / (C * L)) := by
      refine vdc_first (f := fun x => ξ * r * Real.log x) (f' := fun x => ξ * r / x)
        (k := 0) (by positivity) (fun x h => log_deriv _ (hx x h)) (Or.inr ?_) ?_
      · intro x h y _ hxy
        exact div_le_div_of_nonneg_left (by positivity) (hx x h) hxy
      intro x h
      have hl := div_le_div_of_nonneg_left (mul_pos hξ hr).le (hx x h) (h.2.trans hb)
      have hu : ξ * r / x ≤ 1 / 2 := by
        rw [div_le_iff₀ (hx x h)]
        linarith only [ht, ha, h.1]
      simp only [Int.cast_zero, zero_add]
      exact ⟨hl, by linarith⟩
    _ = _ := by field_simp

private lemma log_curvature (hc : 0 < c) (hcC : c ≤ C) (hξ : 0 < ξ) (hL : 0 < L)
    (hr : 0 < r) {x : ℝ} (hl : c * L ≤ x) (hu : x ≤ C * L) :
    -(ξ * r / x ^ 2) ∈ Set.Icc (-(C ^ 2 / c ^ 2 * (ξ * r / (C * L) ^ 2)))
      (-(ξ * r / (C * L) ^ 2)) := by
  have hC := hc.trans_le hcC
  have hx := (mul_pos hc hL).trans_le hl
  constructor
  · apply neg_le_neg
    calc
      _ ≤ ξ * r / (c * L) ^ 2 := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ (mul_pos hc hL).le hl 2)
      _ = _ := by field_simp
  · exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hx.le hu 2))

private lemma log_scale {N : ℝ} (hC : 0 < C) (hξ : 0 < ξ) (hL : 0 < L) (hr : 0 < r)
    (hN : N ≤ C * L) :
    N * Real.sqrt (ξ * r / (C * L) ^ 2) + 1 / Real.sqrt (ξ * r / (C * L) ^ 2) ≤
      max (Real.sqrt ξ) (C / Real.sqrt ξ) * (Real.sqrt r + L / Real.sqrt r) := by
  have hs : Real.sqrt (ξ * r / (C * L) ^ 2) = Real.sqrt ξ * Real.sqrt r / (C * L) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hξ.le, Real.sqrt_sq (by positivity)]
  rw [hs, mul_add]
  apply add_le_add
  · calc
      _ ≤ C * L * (Real.sqrt ξ * Real.sqrt r / (C * L)) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      _ = Real.sqrt ξ * Real.sqrt r := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · calc
      _ = (C / Real.sqrt ξ) * (L / Real.sqrt r) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Uniform second derivative test for the logarithm with an arbitrary linear twist. -/
theorem vdc_log_twist (hc : 0 < c) (hcC : c ≤ C) (hξ : 0 < ξ) (hL : 0 < L) (hr : 0 < r)
    (ha : c * L ≤ (a : ℝ)) (hb : (b : ℝ) ≤ C * L) (θ : ℝ) :
    ‖∑ n ∈ Icc a b, exponential (ξ * r * Real.log n + θ * n)‖ ≤
      8 * (C ^ 2 / c ^ 2) * max (Real.sqrt ξ) (C / Real.sqrt ξ) *
        (Real.sqrt r + L / Real.sqrt r) := by
  have hC := hc.trans_le hcC
  have hx (x : ℝ) (h : x ∈ Set.Icc (a : ℝ) b) : 0 < x :=
    (mul_pos hc hL).trans_le (ha.trans h.1)
  have hK : 1 ≤ C ^ 2 / c ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ hc.le hcC 2
  have hN : ((Icc a b).card : ℝ) ≤ C * L := by
    have ha' : 1 ≤ a := Nat.cast_pos.mp ((mul_pos hc hL).trans_le ha)
    have hsub : Icc a b ⊆ Icc 1 b := Icc_subset_Icc ha' le_rfl
    have hcount : (Icc a b).card ≤ b := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
    exact (Nat.cast_le.mpr hcount).trans hb
  calc
    _ ≤ 8 * (C ^ 2 / c ^ 2) * ((Icc a b).card * Real.sqrt (ξ * r / (C * L) ^ 2) +
          1 / Real.sqrt (ξ * r / (C * L) ^ 2)) := by
      refine vdc_second (f := fun x => ξ * r * Real.log x + θ * x)
        (f' := fun x => ξ * r / x + θ) (f'' := fun x => -(ξ * r / x ^ 2))
        (by positivity) hK ?_ ?_ (Or.inr ?_)
      · intro x h
        exact (log_deriv (ξ * r) (hx x h)).fun_add (hasDerivAt_const_mul θ)
      · intro x h
        simpa only [zero_mul, zero_sub, mul_one, neg_div] using
          (((hasDerivAt_const x (ξ * r)).fun_div (hasDerivAt_id' x) (hx x h).ne').add_const θ)
      · intro x h
        exact log_curvature hc hcC hξ hL hr (ha.trans h.1) (h.2.trans hb)
    _ ≤ _ := by
      rw [mul_assoc (8 * (C ^ 2 / c ^ 2))]
      exact mul_le_mul_of_nonneg_left (log_scale hC hξ hL hr hN) (by positivity)

/-- Untwisted logarithmic sum at every positive frequency. -/
theorem vdc_log (hc : 0 < c) (hcC : c ≤ C) (hξ : 0 < ξ) (hL : 0 < L) (hr : 0 < r)
    (ha : c * L ≤ (a : ℝ)) (hb : (b : ℝ) ≤ C * L) :
    ‖∑ n ∈ Icc a b, exponential (ξ * r * Real.log n)‖ ≤
      8 * (C ^ 2 / c ^ 2) * max (Real.sqrt ξ) (C / Real.sqrt ξ) *
        (Real.sqrt r + L / Real.sqrt r) := by
  simpa only [zero_mul, add_zero] using vdc_log_twist hc hcC hξ hL hr ha hb 0

end Chan.Cubic
