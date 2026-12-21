import CubicTransfer
import CubicEightDefs
import CubicDirMoment
import CubicGramMoment

/-! The bounds which can be transferred from a polynomial of length at most √U. -/

noncomputable section
open Finset
namespace Chan.Cubic.Exchange

structure Pack (U : ℕ) (R K M : ℝ) (f : ℕ → ℝ) : Prop where
  second : (∑ n ∈ band U, f n ^ 2) ≤ M * U
  fourth : (∑ n ∈ band U, f n ^ 4) ≤ M * R * R ^ ((6 : ℝ) / 11)
  clip : (∑ n ∈ band U, clipCost R (f n)) ≤ M * R * K ^ 2

lemma Pack.basic {U : ℕ} {R K M N : ℝ} {f : ℕ → ℝ} (h : Pack U R K M f)
    (hUR : (U : ℝ) ≤ R) (hM : 0 ≤ M) (hK : 0 ≤ K) (hN : K ≤ N) :
    basicCost (band U) R N M f := by
  have hR := (Nat.cast_nonneg U).trans hUR
  exact ⟨h.second.trans (mul_le_mul_of_nonneg_left hUR hM), h.fourth,
    h.clip.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK hN 2) (mul_nonneg hM hR))⟩

lemma level_pos {L : ℝ} (hL : 0 < L) (ξ a b θ : ℝ) (n : ℕ) : 0 ≤ level ξ θ L a b n :=
  div_nonneg (sq_nonneg _) hL.le

lemma small_le {U : ℕ} (hu : 1 ≤ U) : 1 ≤ (U : ℝ) := by exact_mod_cast hu

lemma pow_large {R M : ℝ} (hr : 1 ≤ R) (hm : 1 ≤ M) {ε : ℝ} (he : 0 < ε) :
    1 ≤ M * R ^ ε :=
  (Real.one_le_rpow hr he.le).trans (le_mul_of_one_le_left (by positivity) hm)

theorem short_bounds (h8 : ShortEighth) {c C ξ ε : ℝ}
    (hc : 0 < c) (hC : c ≤ C) (hξ : 0 < ξ)
    (hs : 3 * ξ * Real.log (C / c) ≤ 1 / 4) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (U : ℕ) (R L a b : ℝ), 1 ≤ U → (U : ℝ) ≤ R →
      1 ≤ L → L ≤ Real.sqrt U → LogBox c C L a b →
      ∀ θ, Pack U R L (A * R ^ ε) (level ξ θ L a b) := by
  obtain ⟨D, hD, hd⟩ := dir_moment hc hC hξ hs he
  obtain ⟨B, hB, hb⟩ := h8 c C ξ ε hc hC hξ hs he
  obtain ⟨G, hG, hg⟩ := gram_clip hc hC hξ he
  let A := 2 * D + B + G
  refine ⟨A, by unfold A; linarith, ?_⟩
  intro U R L a b hu hur hl hshort box θ
  have hu' := small_le hu
  have hR := hu'.trans hur
  have hLU : L ≤ U := hshort.trans (Real.sqrt_le_self_iff.mpr (Or.inr hu'))
  have hL2 : L ^ 2 ≤ (U : ℝ) := (Real.le_sqrt box.scale.le (by positivity)).mp hshort
  have hrpow := Real.rpow_le_rpow (by positivity) hur he.le
  constructor
  · refine (hd U U L a b θ hu le_rfl hl hLU box 2 (Or.inl rfl)).trans ?_
    calc
      _ ≤ D * R ^ ε * ((U : ℝ) + U) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrpow hD.le)
          (add_le_add le_rfl hL2) (by positivity) (by positivity)
      _ = (2 * D) * R ^ ε * U := by ring
      _ ≤ _ := by
        have ha : 2 * D ≤ A := by unfold A; linarith
        gcongr
  · refine (hb U L a b θ hu hl hshort box).trans ?_
    have ha : B ≤ A := by unfold A; linarith
    have hb' := zero_lt_one.trans_le hB
    have ha' := hb'.trans_le ha
    gcongr
  · refine (hg U R L a b θ hu hur hl (hLU.trans hur) box).trans ?_
    have ha : G ≤ A := by unfold A; linarith
    gcongr

lemma Cover.pack {U : ℕ} {R L K M D ξ a b x y : ℝ}
    (hc : Cover U D (levelD ξ L a b) (fun θ => level ξ θ K x y))
    (hD : 1 ≤ D) (hM : 1 ≤ M) (hu : 1 ≤ U) (hur : (U : ℝ) ≤ R) (hK : 1 ≤ K)
    (hb : ∀ θ, Pack U R K M (level ξ θ K x y)) :
    Pack U R K ((4 * D) ^ 12 * M) (levelD ξ L a b) := by
  have hR := (small_le hu).trans hur
  have hMR := hur.trans (le_mul_of_one_le_left (zero_le_one.trans hR) hM)
  have hf := levelD_nonneg ξ L a b
  have hg := level_pos (zero_lt_one.trans_le hK) ξ x y
  constructor
  · rw [mul_assoc]
    exact hc.transfer hD (gauge_pow (by decide : 1 ≤ 2) (by decide)) hf hg
      (le_mul_of_one_le_left (by positivity) hM) (fun θ => (hb θ).second)
  · rw [mul_assoc, mul_assoc, ← mul_assoc M]
    exact hc.transfer hD (gauge_pow (by decide : 1 ≤ 4) (by decide)) hf hg
      (hMR.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hR (by norm_num : 0 ≤ (6 : ℝ) / 11)))) (fun θ => (hb θ).fourth)
  · rw [mul_assoc, mul_assoc, ← mul_assoc M]
    exact hc.transfer hD (gauge_clip (zero_le_one.trans hR)) hf hg
      (hMR.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK)))
      (fun θ => (hb θ).clip)

lemma Cover.third {U : ℕ} {R L M D ξ a b : ℝ}
    (hc : Cover U D (levelD ξ L a b) (fun θ => level ξ θ L a b))
    (hD : 1 ≤ D) (hM : 1 ≤ M) (hur : (U : ℝ) ≤ R) (hR : 0 < R) (hL : 0 < L)
    (hb : ∀ θ, (∑ n ∈ band U, level ξ θ L a b n ^ 3) ≤ M * ((U : ℝ) + L ^ 3))
    {N : ℝ} (hN : L ≤ N) :
    (∑ n ∈ band U, levelD ξ L a b n ^ 3) ≤
      (2 * ((4 * D) ^ 12 * M)) * R * max 1 (N ^ 3 / R) := by
  have hX : (U : ℝ) ≤ M * ((U : ℝ) + L ^ 3) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ L ^ 3)).trans
      (le_mul_of_one_le_left (by positivity) hM)
  refine (hc.transfer hD (gauge_pow (by decide : 1 ≤ 3) (by decide))
    (levelD_nonneg _ _ _ _) (level_pos hL _ _ _) hX hb).trans ?_
  have h₁ : (U : ℝ) ≤ R * max 1 (N ^ 3 / R) :=
    hur.trans (le_mul_of_one_le_right hR.le (le_max_left _ _))
  have h₂ : L ^ 3 ≤ R * max 1 (N ^ 3 / R) := by
    rw [mul_comm, ← div_le_iff₀ hR]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hL.le hN 3) hR.le).trans
      (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (zero_le_one.trans hM))
    (by positivity : 0 ≤ (4 * D) ^ 12)).trans_eq (by ring)

end Chan.Cubic.Exchange
