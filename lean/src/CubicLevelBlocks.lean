import CubicLocalAvg

/-!
# From local masses to the fourth power of the level

Average over overlapping integer windows. A point of the original band
belongs to exactly floor(G/2) + 1 windows centered in the enlarged band.
This count also holds at the right endpoint and when the band is a singleton.
-/

noncomputable section
open Finset
namespace Chan.Cubic.Average

lemma width_one {U : ℕ} (hU : 1 ≤ U) : 1 ≤ smoothWidth U := by
  unfold smoothWidth
  exact Real.one_le_rpow (Nat.one_le_cast.mpr hU) (by norm_num)

private def near (U r : ℕ) : Finset ℕ :=
  (band U).filter fun s => r ∈ Icc s (s + ⌊smoothWidth U / 2⌋₊)

private lemma near_dist {U r s : ℕ} (hs : s ∈ near U r) :
    |(s : ℝ) - r| ≤ smoothWidth U / 2 := by
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp (mem_filter.mp hs).2
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h₁))]
  have h : (r : ℝ) ≤ s + (⌊smoothWidth U / 2⌋₊ : ℝ) := by exact_mod_cast h₂
  have hg : 0 ≤ smoothWidth U / 2 := by unfold smoothWidth; positivity
  linarith [Nat.floor_le hg]

private lemma sum_near {U : ℕ} (hU : 1 ≤ U) (f : ℕ → ℝ) :
    (∑ r ∈ wideBand U, ∑ s ∈ near U r, f s) =
      ((⌊smoothWidth U / 2⌋₊ : ℝ) + 1) * ∑ s ∈ band U, f s := by
  have hg : smoothWidth U ≤ U := by
    unfold smoothWidth
    exact Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hU) (by norm_num)
  have hw : ⌊smoothWidth U / 2⌋₊ ≤ U :=
    Nat.floor_le_of_le (by linarith [width_one hU] : smoothWidth U / 2 ≤ U)
  simp_rw [near, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hl, hu⟩ := mem_Ico.mp hs
  have hsub : Icc s (s + ⌊smoothWidth U / 2⌋₊) ⊆ wideBand U := by
    intro r hr
    obtain ⟨hl', hu'⟩ := mem_Icc.mp hr
    refine mem_Icc.mpr ⟨?_, by omega⟩
    have h : (U : ℝ) ≤ r := Nat.cast_le.mpr (hl.trans hl')
    exact Nat.ceil_le.mpr (by linarith [Nat.cast_nonneg (α := ℝ) U])
  rw [← sum_filter, filter_mem_eq_of_subset hsub, sum_const, nsmul_eq_mul,
    Nat.card_Icc, show s + ⌊smoothWidth U / 2⌋₊ + 1 - s = ⌊smoothWidth U / 2⌋₊ + 1 by omega]
  rw [Nat.cast_add, Nat.cast_one]

private lemma fourth_sum (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 4 ≤ (∑ i ∈ s, f i) ^ 4 := by
  calc
    _ ≤ ∑ i ∈ s, (∑ j ∈ s, f j) ^ 3 * f i := by
      refine sum_le_sum fun i hi => ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf i)
        (single_le_sum (fun j _ => hf j) hi) 3) (hf i)
    _ = _ := by rw [← mul_sum, pow_succ _ 3]

private lemma window_bound {K G e : ℝ} (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (s : Finset ℕ)
    (h : (∑ i ∈ s, f i) ≤ K * G * (1 + e)) :
    (∑ i ∈ s, f i ^ 4) ≤ (2 * K) ^ 2 * G ^ 2 * (∑ i ∈ s, f i ^ 2) +
      (2 * K) ^ 4 * G ^ 4 * e ^ 4 := by
  rcases le_total (∑ i ∈ s, f i) (2 * K * G) with hl | hh
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_pow, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' := (single_le_sum (fun j _ => hf j) hi).trans hl
    rw [show f i ^ 4 = f i ^ 2 * f i ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf i) hi' 2) (sq_nonneg _)
  · refine le_add_of_nonneg_of_le (by positivity) ((fourth_sum s f hf).trans ?_)
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (sum_nonneg (fun i _ => hf i)) (by linarith only [h, hh]) 4

/-- A local estimate on the level, charged to a second moment of the level
and a fourth moment of the error on the enlarged band. -/
theorem levels_fourth {U : ℕ} (hU : 1 ≤ U) {K : ℝ}
    (f e : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (havg : ∀ r : ℕ, ∀ s : Finset ℕ, (∀ m ∈ s, |(m : ℝ) - r| ≤ smoothWidth U / 2) →
      (∑ m ∈ s, f m) ≤ K * smoothWidth U * (1 + e r)) :
    (∑ m ∈ band U, f m ^ 4) ≤
      (2 * K) ^ 2 * smoothWidth U ^ 2 * (∑ m ∈ band U, f m ^ 2) +
      2 * (2 * K) ^ 4 * smoothWidth U ^ 3 * (∑ r ∈ wideBand U, e r ^ 4) := by
  have hg : 0 ≤ smoothWidth U := zero_le_one.trans (width_one hU)
  have hsum := sum_le_sum (s := wideBand U) fun r _ =>
    window_bound f hf (near U r) (havg r _ (fun _ hm => near_dist hm))
  rw [sum_near hU (fun i => f i ^ 4), sum_add_distrib, ← mul_sum,
    sum_near hU (fun i => f i ^ 2), ← mul_sum] at hsum
  let G := smoothWidth U
  let N := (⌊G / 2⌋₊ : ℝ) + 1
  have hn : 0 < N := by unfold N; positivity
  have hG : G ≤ 2 * N := by unfold N; linarith [Nat.lt_floor_add_one (G / 2)]
  apply (mul_le_mul_iff_right₀ hn).mp
  refine hsum.trans ?_
  rw [mul_add N]
  refine add_le_add (mul_left_comm _ _ _).le ?_
  calc
    _ = G * ((2 * K) ^ 4 * G ^ 3 * ∑ r ∈ wideBand U, e r ^ 4) := by unfold G; ring
    _ ≤ 2 * N * ((2 * K) ^ 4 * G ^ 3 * ∑ r ∈ wideBand U, e r ^ 4) :=
      mul_le_mul_of_nonneg_right hG (by unfold G; positivity)
    _ = _ := by unfold G; ring

end Chan.Cubic.Average
