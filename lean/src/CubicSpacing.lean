import CubicMomentDefs
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A finite mean square for separated phases

The geometric sum telescopes with the first-difference kernel. The row bound
uses the ranks of distinct positive offsets, so its logarithm depends on the
number of phases even for sparse index sets.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chan.Cubic
open Transition

private lemma dp_geom_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ 1 / 2) (a : ℝ) (N : ℕ) :
    ‖∑ n ∈ range N, exponential ((a + n) * x)‖ ≤ x⁻¹ := by
  have hs : x ∈ Set.Icc x (1 - x) := ⟨le_rfl, by linarith⟩
  let f (n : ℕ) := KusminLandau.kernel x * exponential ((a + n) * x)
  have hstep (n : ℕ) : exponential ((a + n) * x) = f (n+1) - f n := by
    unfold f
    rw [show (a + ((n+1:ℕ) : ℝ)) * x = x + (a + n) * x by push_cast; ring,
      exp_add, ← mul_assoc, KusminLandau.kernel_mul_exp hx hs]
    ring
  have hf (n : ℕ) : ‖f n‖ ≤ 1 / (4 * x) := by
    unfold f
    rw [norm_mul, exp_norm, mul_one]
    exact KusminLandau.norm_kernel_le hx hs
  rw [sum_congr rfl (fun n _ => hstep n), sum_range_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (hf N) (hf 0)).trans ?_)
  field_simp
  norm_num

/-- Finite geometric sum on an arbitrary translate of the integer lattice. -/
theorem dir_geom {x : ℝ} (hx : x ≠ 0) (hu : |x| ≤ 1 / 2) (a : ℝ) (N : ℕ) :
    ‖∑ n ∈ range N, exponential ((a + n) * x)‖ ≤ |x|⁻¹ := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [abs_of_neg h] at hu ⊢
    have he := dp_geom_pos (neg_pos.mpr h) hu a N
    simpa only [mul_neg, exp_neg, ← map_sum, Complex.norm_conj] using he
  · rw [abs_of_pos h] at hu ⊢
    exact dp_geom_pos h hu a N

private lemma dp_reciprocals (s : Finset ℕ) (N : ℕ)
    (hN : s.card ≤ N) (hs : ∀ i ∈ s, 0 < i) :
    (∑ i ∈ s, (i : ℝ)⁻¹) ≤ 1 + Real.log N := by
  let rank (i : ℕ) := (s.filter (· ≤ i)).card
  have hmono : StrictMonoOn rank (s : Set ℕ) := by
    intro i _ j hj hij
    apply card_lt_card
    refine ⟨?_, fun h => ?_⟩
    · intro k hk
      obtain ⟨hk, hki⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨hk, hki.trans hij.le⟩
    · exact hij.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨hj, le_rfl⟩))).2
  have hpos (i : ℕ) (hi : i ∈ s) : 0 < rank i :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, le_rfl⟩⟩
  have hle (i : ℕ) : rank i ≤ i := by
    have hsub : s.filter (· ≤ i) ⊆ Icc 1 i := by
      intro k hk
      obtain ⟨hk, hki⟩ := mem_filter.mp hk
      exact mem_Icc.mpr ⟨hs k hk, hki⟩
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  have hlog := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hlog
  refine le_trans ?_ hlog
  refine sum_le_sum_of_injOn rank hmono.injOn ?_ ?_ (by intros; positivity)
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨hpos i hi, (card_filter_le _ _).trans hN⟩
  · intro i hi
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpos i hi)) (Nat.cast_le.mpr (hle i))

private lemma dp_offset (s : Finset ℕ) (f : ℕ → ℕ)
    (hj : ∀ i j, f i ≠ 0 → f j ≠ 0 → f i = f j → i = j) :
    (∑ i ∈ s, (f i : ℝ)⁻¹) ≤ 1 + Real.log s.card := by
  let t := s.filter (fun i => f i ≠ 0)
  have hi : Set.InjOn f (t : Set ℕ) := by
    intro i hi j hj'
    exact hj i j (mem_filter.mp hi).2 (mem_filter.mp hj').2
  calc
    _ = ∑ i ∈ t, (f i : ℝ)⁻¹ := by
      symm
      refine sum_subset (filter_subset _ _) fun i hi hn => ?_
      have h : f i = 0 := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hi, h⟩)
      simp [h]
    _ = ∑ k ∈ t.image f, (k : ℝ)⁻¹ :=
      (sum_image (f := fun k : ℕ => (k : ℝ)⁻¹) hi).symm
    _ ≤ _ := by
      apply dp_reciprocals _ _ (card_image_le.trans (card_filter_le _ _))
      intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      exact Nat.pos_of_ne_zero (mem_filter.mp hi).2

/-- Sum the reciprocal gaps on the two sides of a fixed index. -/
theorem dir_gap_sum (s : Finset ℕ) (i : ℕ) :
    (∑ j ∈ s, |(i : ℝ) - j|⁻¹) ≤ 2 * (1 + Real.log s.card) := by
  have hleft := dp_offset s (fun j => i - j) (by intro x y hx hy h; omega)
  have hright := dp_offset s (fun j => j - i) (by intro x y hx hy h; omega)
  have he (j : ℕ) :
      |(i : ℝ) - j|⁻¹ = ((i - j : ℕ) : ℝ)⁻¹ + ((j - i : ℕ) : ℝ)⁻¹ := by
    rcases le_total j i with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)), Nat.cast_sub h,
        Nat.sub_eq_zero_of_le h, Nat.cast_zero, inv_zero, add_zero]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)), Nat.cast_sub h,
        Nat.sub_eq_zero_of_le h, Nat.cast_zero, inv_zero, zero_add]
  simp_rw [he, sum_add_distrib, two_mul]
  exact add_le_add hleft hright

end Chan.Cubic
