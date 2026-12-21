import CubicGramCoeff
import CubicGramRow
import CubicGramClip

/-!
# The clipped moment of a twisted logarithmic sum

A single coefficient vector represents the square of the sum on every
frequency window. The Gram estimate therefore applies with one common
constant, also independent of the linear twist.
-/

noncomputable section
open Finset

namespace Chan.Cubic
open Chan.Transition

private lemma gram_loss {A D ε R : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hε : 0 < ε) (hR : 1 ≤ R) (X : ℝ) :
    A * R ^ ε * (D * (1 + Real.log R) * X ^ 2) ≤
      ((1 + A * D * (1 + 1 / ε)) * R ^ ε * X) ^ 2 := by
  have hp := zero_lt_one.trans_le hR
  have hlog : 1 + Real.log R ≤ (1 + 1 / ε) * R ^ ε := by
    have hh : Real.log R ≤ (1 / ε) * R ^ ε :=
      (Real.log_le_rpow_div hp.le hε).trans_eq (by ring)
    linarith only [hh, Real.one_le_rpow hR hε.le]
  have hd : 0 < A * D * (1 + 1 / ε) := by positivity
  calc
    _ ≤ A * R ^ ε * (D * ((1 + 1 / ε) * R ^ ε) * X ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog hD.le) (sq_nonneg X)) (by positivity)
    _ = A * D * (1 + 1 / ε) * (R ^ ε * X) ^ 2 := by ring
    _ ≤ (1 + A * D * (1 + 1 / ε)) ^ 2 * (R ^ ε * X) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [hd, sq_nonneg (A * D * (1 + 1 / ε))]
    _ = _ := by ring

/-- Weighted estimate (14) for every subset of the band of diameter at most t⁴.
The constant is uniform in both real endpoints and the additive twist. -/
theorem gram_window {c C ξ ε : ℝ} (hc : 0 < c) (hC : c ≤ C) (hξ : 0 < ξ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (U : ℕ) (R L a b θ : ℝ), (U : ℝ) ≤ R → 1 ≤ L → L ≤ R →
      LogBox c C L a b → Gram.Window U L (B * R ^ ε) (level ξ θ L a b) := by
  obtain ⟨A, hA, hcoeff⟩ := gram_coeff hc hC hξ hε
  obtain ⟨D, hD, hform⟩ := Gram.form hc hC hξ
  let B := 1 + A * D * (1 + 1 / ε)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B, hB, ?_⟩
  intro U R L a b θ hUR hL hLR box
  obtain ⟨z, hz, he⟩ := hcoeff R L a b θ hL hLR box
  intro t ht J hJ hd w hw
  have hR := hL.trans hLR
  have hR' := zero_lt_one.trans_le hR
  have hL' := box.scale
  have ht' := zero_lt_one.trans_le ht
  have hB' := zero_lt_one.trans_le hB
  have hw' := sum_nonneg hw
  have hlog := Real.log_nonneg hR
  have hrow := hform U R L t hR hUR hL' ht J hJ hd w hw
  apply le_of_sq_le_sq _ (by positivity)
  simp_rw [he]
  refine (Gram.matrix J (lattice (c ^ 2 * L ^ 2) (C ^ 2 * L ^ 2))
    (fun i m => exponential (ξ * i * Real.log m)) z w hw).trans ?_
  refine (mul_le_mul_of_nonneg_left hrow (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right hz (by positivity)).trans ?_
  exact gram_loss hA hD hε hR _

/-- The clipped sixth moment in (G), for all positive band and length scales
up to R and all fixed linear twists. -/
theorem gram_clip {c C ξ δ : ℝ} (hc : 0 < c) (hC : c ≤ C) (hξ : 0 < ξ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (U : ℕ) (R L a b θ : ℝ), 1 ≤ U → (U : ℝ) ≤ R →
      1 ≤ L → L ≤ R → LogBox c C L a b →
        (∑ n ∈ band U, clipCost R (level ξ θ L a b n)) ≤ K * R ^ δ * R * L ^ 2 := by
  let ε := δ / 7
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨B, hB, hwindow⟩ := gram_window hc hC hξ hε
  have hB' := zero_lt_one.trans_le hB
  have h16 := Real.log_pos (by norm_num : (1 : ℝ) < 16)
  refine ⟨B ^ 6 * (64 + 3072 * (1 + 1 / ε / Real.log 16)), by positivity, ?_⟩
  intro U R L a b θ _ hUR hL hLR box
  have hf (n : ℕ) : 0 ≤ level ξ θ L a b n :=
    div_nonneg (sq_nonneg _) box.scale.le
  have bound := Gram.clipped_rpow hB hε (hwindow U R L a b θ hUR hL hLR box)
    hUR (hL.trans hLR) hL hf
  rwa [show ε * 7 = δ by unfold ε; ring] at bound

end Chan.Cubic
