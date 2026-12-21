import CubicSqrtMoment

/-!
# The four square root spacing estimate

The Fejér length is the ceiling of the smaller of M √M and √M / (4δ).
Taking the ceiling retains a nonempty grid even for very large tolerances.
The logarithm comes from finite harmonic sums.
-/

noncomputable section
open Finset

namespace Chan.Cubic
open SqrtSpacing

private lemma sqrt_grid_cost {M δ : ℝ} {N : ℕ} (hM : 0 < M) (hδ : 0 < δ)
    (hN : min (M * Real.sqrt M) (Real.sqrt M / (4 * δ)) ≤ (N : ℝ)) :
    M ^ 4 ≤ 4 * (M ^ ((5 : ℝ) / 2) + δ * M ^ ((7 : ℝ) / 2)) * N := by
  have h5 : M ^ ((5 : ℝ) / 2) = M ^ 2 * Real.sqrt M := by
    rw [show (5 : ℝ) / 2 = (2 : ℕ) + 1 / 2 by norm_num,
      Real.rpow_add hM, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have h7 : M ^ ((7 : ℝ) / 2) = M ^ 3 * Real.sqrt M := by
    rw [show (7 : ℝ) / 2 = (3 : ℕ) + 1 / 2 by norm_num,
      Real.rpow_add hM, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [h5, h7]
  rcases le_total (M * Real.sqrt M) (Real.sqrt M / (4 * δ)) with h | h
  · rw [min_eq_left h] at hN
    calc
      _ = M ^ 2 * Real.sqrt M * (M * Real.sqrt M) := by
        rw [show M ^ 2 * Real.sqrt M * (M * Real.sqrt M) =
          M ^ 3 * Real.sqrt M ^ 2 by ring, Real.sq_sqrt hM.le]
        ring
      _ ≤ _ := by
        refine mul_le_mul ?_ hN (by positivity) (by positivity)
        linarith only [show 0 ≤ M ^ 2 * Real.sqrt M by positivity,
          show 0 ≤ δ * (M ^ 3 * Real.sqrt M) by positivity]
  · rw [min_eq_right h] at hN
    calc
      _ = 4 * (δ * (M ^ 3 * Real.sqrt M)) * (Real.sqrt M / (4 * δ)) := by
        rw [show 4 * (δ * (M ^ 3 * Real.sqrt M)) * (Real.sqrt M / (4 * δ)) =
          M ^ 3 * Real.sqrt M ^ 2 by field_simp, Real.sq_sqrt hM.le]
        ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num))
        hN (by positivity) (by positivity)

/-- Estimate (12) for the full closed dyadic interval and every positive tolerance. -/
theorem sqrt_spacing : ∃ C : ℝ, 0 < C ∧ ∀ M δ : ℝ, 1 ≤ M → 0 < δ →
    let S := Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊
    ((((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun p => |sqrtGap p| ≤ δ).card : ℝ) ≤
      C * (1 + Real.log M) * (M ^ ((5 : ℝ) / 2) + δ * M ^ ((7 : ℝ) / 2)) := by
  refine ⟨32 * (512 + 264 ^ 3), by norm_num, ?_⟩
  intro M δ hM hδ
  have hp := zero_lt_one.trans_le hM
  have hlog := Real.log_nonneg hM
  let T := min (M * Real.sqrt M) (Real.sqrt M / (4 * δ))
  let N := ⌈T⌉₊
  have ht : 0 < T := lt_min (by positivity) (by positivity)
  have hn : 0 < N := Nat.one_le_ceil_iff.mpr ht
  have hsize : (N : ℝ) ≤ 2 * (M * Real.sqrt M) := by
    have h1 := one_le_mul_of_one_le_of_one_le hM (Real.one_le_sqrt.mpr hM)
    have hu : T ≤ M * Real.sqrt M := min_le_left _ _
    unfold N
    linarith only [Nat.ceil_lt_add_one ht.le, h1, hu]
  have hsmall (k : ℕ) (hk : k ∈ range N) : (k : ℝ) * δ ≤ Real.sqrt M / 4 := by
    have hk' : (k : ℝ) < T := Nat.add_one_le_ceil_iff.mp (mem_range.mp hk)
    have hb := (le_div_iff₀ (by positivity : 0 < 4 * δ)).mp (hk'.le.trans (min_le_right _ _))
    linarith only [hb]
  have hcost := sqrt_grid_cost hp hδ (show T ≤ (N : ℝ) from Nat.le_ceil T)
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hn : 0 < (N : ℝ))).mp
  refine (fejer (points M) hp hn hsmall).trans ?_
  refine (mul_le_mul_of_nonneg_left (fourth_moment hM hsize) (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
  calc
    _ = 8 * (512 + 264 ^ 3) * (1 + Real.log M) * M ^ 4 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcost (by positivity :
      0 ≤ 8 * (512 + 264 ^ 3) * (1 + Real.log M))).trans_eq (by ring)

end Chan.Cubic
