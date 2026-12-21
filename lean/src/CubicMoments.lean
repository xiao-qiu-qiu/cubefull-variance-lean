import CubicMixed

/-! The single-axis estimates used by the three-axis argument. -/

noncomputable section
open Finset
namespace Chan.Cubic

/-- Only the upper bound for the scale L is used on a sieved coordinate. -/
structure AxisBounds (U : ℕ) (R L M : ℝ) (f : ℕ → ℝ) : Prop where
  second : (∑ n ∈ band U, f n^2) ≤ M * U
  direct : ∀ N : ℝ, 1/2 ≤ N → L ≤ N → basicCost (band U) R N M f
  dual : L ≤ R → basicCost (band U) R (R/L) M f
  third : ∀ N : ℝ, 1/2 ≤ N → L ≤ N →
    (∑ n ∈ band U, f n^3) ≤ M * R * max 1 (N^3/R)
  flat : R ≤ L → ∀ n ∈ band U, f n ≤ M

def MomentBound (ξ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 1 ≤ K ∧
    ∀ (U : ℕ) (R L a b : ℝ), 1 ≤ U → (U:ℝ) ≤ R →
      LogBox (1/16) 16 L a b → AxisBounds U R L (K * R^δ) (levelD ξ L a b)

/-- The three fixed log coordinates used for the cube-full problem. -/
def AllMoments : Prop :=
  MomentBound (1/256) ∧ MomentBound ((4/3)/256) ∧ MomentBound ((5/3)/256)

lemma band_card (U : ℕ) : (band U).card = U := by
  rw [band,Nat.card_Ico]
  omega

lemma band_mem {n U : ℕ} : n ∈ band U ↔ U ≤ n ∧ n < 2*U := Finset.mem_Ico

lemma levelD_nonneg (ξ L a b : ℝ) (n : ℕ) : 0 ≤ levelD ξ L a b n := sq_nonneg _

lemma mass_pos {L : ℝ} (hL : 0 < L) : 0 < mass L := lt_min hL (Real.sqrt_pos_of_pos hL)

lemma mass_sq {L : ℝ} (hL : 0 < L) : mass L ^ 2 ≤ L :=
  (pow_le_pow_left₀ (mass_pos hL).le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hL.le)

lemma raw_level {L : ℝ} (hl : 0 < L) (ξ a b : ℝ) (n : ℕ) :
    ‖remSum ξ n a b‖^2 = mass L^2 * levelD ξ L a b n := by
  rw [levelD,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ (mass_pos hl).ne')]

lemma basicCost.mono {S : Finset ℕ} {R N M M' : ℝ} {f : ℕ → ℝ}
    (h : basicCost S R N M f) (hr : 0 ≤ R) (hm : M ≤ M') : basicCost S R N M' f := by
  refine ⟨h.1.trans ?_,h.2.1.trans ?_,h.2.2.trans ?_⟩ <;> gcongr

lemma AxisBounds.mono {U : ℕ} {R L M M' : ℝ} {f : ℕ → ℝ}
    (h : AxisBounds U R L M f) (hr : 0 ≤ R) (hm : M ≤ M') : AxisBounds U R L M' f := by
  refine ⟨h.second.trans (by gcongr),fun N hn hl => (h.direct N hn hl).mono hr hm,
    fun hl => (h.dual hl).mono hr hm,fun N hn hl => (h.third N hn hl).trans ?_,
    fun hl n hn => (h.flat hl n hn).trans hm⟩
  gcongr

theorem AllMoments.uniform (h : AllMoments) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (U : ℕ) (R : ℝ), 1 ≤ U → (U:ℝ) ≤ R →
      ∀ (ξ L a b : ℝ), ξ ∈ ({1/256,(4/3)/256,(5/3)/256} : Set ℝ) →
        LogBox (1/16) 16 L a b → AxisBounds U R L (K * R^δ) (levelD ξ L a b) := by
  obtain ⟨c,hc,h1⟩ := h.1 _ hδ
  obtain ⟨d,hd,h2⟩ := h.2.1 _ hδ
  obtain ⟨e,he,h3⟩ := h.2.2 _ hδ
  refine ⟨c+d+e,by linarith,?_⟩
  intro U R hu hr ξ L a b hξ hl
  have hr' : 0 ≤ R := (Nat.cast_nonneg U).trans hr
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hξ
  rcases hξ with rfl|rfl|rfl
  · exact (h1 U R L a b hu hr hl).mono hr' (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (h2 U R L a b hu hr hl).mono hr' (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (h3 U R L a b hu hr hl).mono hr' (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Chan.Cubic
