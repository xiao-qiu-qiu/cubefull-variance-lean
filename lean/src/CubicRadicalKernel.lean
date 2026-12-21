import CubicRadicalAbel
import CubicSqrtSpacing

/-!
# Summing the reciprocal radical gap

Removing a largest gap leaves a smaller set to which the same spacing bound
applies. The harmonic sum of these charges avoids separate dyadic counts for
stationary and nonstationary phases.
-/

noncomputable section
open Finset

namespace Chan.Cubic.Radical

def decay (t : ℝ) (p : Quad) := (1 + |sqrtGap p| * t ^ 9)⁻¹

private lemma by_rank (s : Finset Quad) (f : Quad → ℝ) (H : ℝ)
    (hh : ∀ u ⊆ s, u.Nonempty → ∃ p ∈ u, (u.card : ℝ) * f p ≤ H) :
    (∑ p ∈ s, f p) ≤ H * (harmonic s.card : ℝ) := by
  have aux (u : Finset Quad) (hu : u ⊆ s) :
      (∑ p ∈ u, f p) ≤ H * (harmonic u.card : ℝ) := by
    induction u using Finset.strongInductionOn with
    | _ u ih =>
      rcases u.eq_empty_or_nonempty with rfl | hn
      · simp [harmonic]
      obtain ⟨p, hp, hcost⟩ := hh u hu hn
      have hyp := ih (u.erase p) (erase_ssubset hp) ((erase_subset _ _).trans hu)
      have hpos : 0 < (u.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
      have hr : (harmonic u.card : ℝ) =
          (harmonic (u.erase p).card : ℝ) + (u.card : ℝ)⁻¹ := by
        rw [← card_erase_add_one hp, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      rw [← sum_erase_add _ _ hp, hr, mul_add, ← div_eq_mul_inv]
      exact add_le_add hyp ((le_div_iff₀ hpos).mpr (by rwa [mul_comm]))
  exact aux s (Subset.refl s)

private lemma tuple_log {M : ℝ} (hM : 1 ≤ M) :
    1 + Real.log (tuples M).card ≤ 5 * (1 + Real.log M) := by
  have hp := zero_lt_one.trans_le hM
  have hl := Real.log_nonneg hM
  have hc : ((tuples M).card : ℝ) ≤ (2 * M) ^ 4 := by
    have h : ((radicalIndices M).card : ℝ) ≤ 2 * M := SqrtSpacing.points_card hp
    simp only [tuples, card_product, Nat.cast_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 4)
    exact le_of_eq (by ring)
  by_cases hn : (tuples M).card = 0
  · rw [hn, Nat.cast_zero, Real.log_zero]
    linarith
  have hb := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hc
  rw [Real.log_pow, Real.log_mul (by norm_num) hp.ne'] at hb
  push_cast at hb
  linarith only [hb, hl, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem sum_decay :
    ∃ H : ℝ, 0 < H ∧ ∀ M t : ℝ, 1 ≤ M → 0 < t →
      (∑ p ∈ tuples M, decay t p) ≤
        H * (1 + Real.log M) ^ 2 * (M ^ ((5 : ℝ) / 2) + M ^ ((7 : ℝ) / 2) / t ^ 9) := by
  obtain ⟨C, hC, hcount⟩ := sqrt_spacing
  refine ⟨5 * C, by positivity, ?_⟩
  intro M t hM ht
  have hp := zero_lt_one.trans_le hM
  have hl := Real.log_nonneg hM
  let X := M ^ ((5 : ℝ) / 2)
  let Y := M ^ ((7 : ℝ) / 2)
  let H := C * (1 + Real.log M) * (X + Y / t ^ 9)
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have charge (s : Finset Quad) (hs : s ⊆ tuples M) (hn : s.Nonempty) :
      ∃ p ∈ s, (s.card : ℝ) * decay t p ≤ H := by
    obtain ⟨p, hps, hmax⟩ := s.exists_max_image (fun p => |sqrtGap p|) hn
    let W := 1 + |sqrtGap p| * t ^ 9
    have hw : 1 ≤ W := le_add_of_nonneg_right (by positivity)
    have hw' := zero_lt_one.trans_le hw
    have hgap : |sqrtGap p| ≤ W / t ^ 9 :=
      (le_div_iff₀ (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)
    have hsub : s ⊆ (tuples M).filter (fun q => |sqrtGap q| ≤ W / t ^ 9) :=
      fun q hq => mem_filter.mpr ⟨hs hq, (hmax q hq).trans hgap⟩
    refine ⟨p, hps, ?_⟩
    change (s.card : ℝ) * W⁻¹ ≤ H
    rw [← div_eq_mul_inv, div_le_iff₀ hw']
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    refine (hcount M (W / t ^ 9) hM (by positivity)).trans ?_
    change C * (1 + Real.log M) * (X + W / t ^ 9 * Y) ≤ H * W
    unfold H
    rw [mul_assoc (C * (1 + Real.log M)), add_mul X]
    refine mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right hX hw)
      (le_of_eq (by ring))) (by positivity)
  refine (by_rank (tuples M) (decay t) H charge).trans ?_
  have hh := (harmonic_le_one_add_log _).trans (tuple_log hM)
  refine (mul_le_mul_of_nonneg_left hh hH).trans_eq ?_
  unfold H X Y
  ring

end Chan.Cubic.Radical
