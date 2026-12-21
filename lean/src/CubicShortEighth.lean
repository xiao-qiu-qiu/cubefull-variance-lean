import CubicLocalMass
import CubicLevelBlocks
import CubicDirMoment

/-!
# The short twisted eighth moment from the local fourth moment

At smoothing width U^(3/11), the second moment of the normalized level
and the fourth moment of the local error both contribute U^(17/11),
up to the prescribed power loss.
-/

noncomputable section
namespace Chan.Cubic
open Average

private lemma smooth_square (U : ℕ) :
    smoothWidth U ^ 2 = (U : ℝ) ^ ((6 : ℝ) / 11) := by
  rw [smoothWidth, ← Real.rpow_mul_natCast (Nat.cast_nonneg U)]
  congr 1
  norm_num

private lemma smooth_balance {U : ℕ} (hu : 0 < (U : ℝ)) :
    smoothWidth U ^ 3 * (U : ℝ) ^ ((8 : ℝ) / 11) =
      (U : ℝ) * (U : ℝ) ^ ((6 : ℝ) / 11) := by
  calc
    _ = (U : ℝ) ^ ((1 : ℝ) + 6 / 11) := by
      rw [smoothWidth, ← Real.rpow_mul_natCast hu.le, ← Real.rpow_add hu]
      congr 1
      norm_num
    _ = _ := by rw [Real.rpow_add hu, Real.rpow_one]

private lemma balance_moments {U : ℕ} (hu : 0 < (U : ℝ))
    {K A B δ X Y : ℝ} (hX : X ≤ 2 * A * (U : ℝ) ^ δ * U)
    (hY : Y ≤ B * (U : ℝ) ^ δ * (U : ℝ) ^ ((8 : ℝ) / 11)) :
    (2 * K) ^ 2 * smoothWidth U ^ 2 * X + 2 * (2 * K) ^ 4 * smoothWidth U ^ 3 * Y ≤
      ((2 * K) ^ 2 * (2 * A) + 2 * (2 * K) ^ 4 * B) *
        (U : ℝ) ^ δ * U * (U : ℝ) ^ ((6 : ℝ) / 11) := by
  have hg : 0 ≤ smoothWidth U := by unfold smoothWidth; positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ (2 * K) ^ 2 *
    smoothWidth U ^ 2)) (mul_le_mul_of_nonneg_left hY
      (by positivity : 0 ≤ 2 * (2 * K) ^ 4 * smoothWidth U ^ 3))).trans_eq ?_
  rw [smooth_square]
  have he := congrArg (fun x => 2 * (2 * K) ^ 4 * B * (U : ℝ) ^ δ * x)
    (smooth_balance hu)
  linarith only [he]

/-- The only remaining moment input is the fourth moment of the triangular error. -/
theorem short_eighth_of_local (h : LocalFourth) : ShortEighth := by
  intro c C ξ δ hc hC hξ hsmall hδ
  obtain ⟨A, hA, hsecond⟩ := dir_moment hc hC hξ hsmall hδ
  obtain ⟨B, _, hfourth⟩ := h c C ξ δ hc hC hξ hsmall hδ
  let K := 16 * (C + 2)
  let D := (2 * K) ^ 2 * (2 * A) + 2 * (2 * K) ^ 4 * B
  refine ⟨max 1 D, le_max_left _ _, ?_⟩
  intro U L a b θ hU hL hshort box
  have hu : (1 : ℝ) ≤ U := Nat.one_le_cast.mpr hU
  have hu' := zero_lt_one.trans_le hu
  have hLU := hshort.trans (Real.sqrt_le_self_iff.mpr (.inr hu))
  have hL2 : L ^ 2 ≤ (U : ℝ) :=
    (pow_le_pow_left₀ box.scale.le hshort 2).trans_eq (Real.sq_sqrt hu'.le)
  have hX : (∑ m ∈ band U, level ξ θ L a b m ^ 2) ≤ 2 * A * (U : ℝ) ^ δ * U := by
    refine (hsecond U U L a b θ hU le_rfl hL hLU box 2 (.inl rfl)).trans ?_
    calc
      _ ≤ A * (U : ℝ) ^ δ * (U + (U : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hL2) (by positivity)
      _ = _ := by ring
  have hY := hfourth U L a b θ hU hL hshort box
  have hF (m : ℕ) : 0 ≤ level ξ θ L a b m := div_nonneg (sq_nonneg _) box.scale.le
  have hlocal := levels_fourth hU (K := K) (level ξ θ L a b) (fun r => ‖localError U ξ θ L a b r‖)
    hF (level_mass (width_one hU) hc hξ hsmall box θ)
  refine (hlocal.trans (balance_moments (K := K) hu' hX hY)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 D) (by positivity)) hu'.le) (by positivity)

end Chan.Cubic
