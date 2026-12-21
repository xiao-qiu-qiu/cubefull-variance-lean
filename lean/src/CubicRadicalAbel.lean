import CubicRadical
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
# Abel summation for the four coefficients

Only differences inside the band enter summation by parts. In particular
no pointwise estimate of a coefficient one step beyond the band is needed.
-/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chan.Cubic.Radical

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def tuples (M : ℝ) : Finset Quad :=
  (radicalIndices M ×ˢ radicalIndices M) ×ˢ (radicalIndices M ×ˢ radicalIndices M)

def coeff (z : ℕ → ℕ → ℂ) (p : Quad) (n : ℕ) : ℂ :=
  (z p.1.1 n * z p.1.2 n) * conj (z p.2.1 n * z p.2.2 n)

structure BV (a b : ℕ) (z : ℕ → ℂ) (B V : ℝ) : Prop where
  size : ∀ n ∈ Icc a b, ‖z n‖ ≤ B
  change : (∑ n ∈ Ico a b, ‖z (n + 1) - z n‖) ≤ V

variable {a b : ℕ} {z w : ℕ → ℂ} {B V C W H : ℝ}

lemma BV.mul (hz : BV a b z B V) (hw : BV a b w C W) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    BV a b (fun n => z n * w n) (B * C) (B * W + V * C) := by
  constructor
  · intro n hn
    rw [norm_mul]
    exact mul_le_mul (hz.size n hn) (hw.size n hn) (norm_nonneg _) hB
  calc
    _ ≤ ∑ n ∈ Ico a b, (B * ‖w (n + 1) - w n‖ + ‖z (n + 1) - z n‖ * C) := by
      refine sum_le_sum fun n hn => ?_
      have hn' : n + 1 ∈ Icc a b := mem_Icc.mpr
        ⟨(mem_Ico.mp hn).1.trans (Nat.le_succ _), (mem_Ico.mp hn).2⟩
      rw [show z (n + 1) * w (n + 1) - z n * w n =
        z (n + 1) * (w (n + 1) - w n) + (z (n + 1) - z n) * w n by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hz.size _ hn') (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hw.size _ (Ico_subset_Icc_self hn)) (norm_nonneg _))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hw.change hB)
        (mul_le_mul_of_nonneg_right hz.change hC)

lemma BV.conjugate (hz : BV a b z B V) : BV a b (fun n => conj (z n)) B V := by
  constructor
  · intro n hn
    simpa only [Complex.norm_conj] using hz.size n hn
  · simp only [← map_sub, Complex.norm_conj]
    exact hz.change

private lemma abel_identity (hab : a ≤ b) (z f : ℕ → ℂ) :
    (∑ n ∈ Icc a b, z n * f n) =
      z b * (∑ n ∈ Icc a b, f n) -
      ∑ n ∈ Ico a b, (z (n + 1) - z n) * ∑ i ∈ Icc a n, f i := by
  let G (n : ℕ) := z n * ∑ i ∈ Ico a n, f i
  have he (n : ℕ) (hn : n ∈ Ico a b) : z n * f n =
      (G (n + 1) - G n) - (z (n + 1) - z n) * (∑ i ∈ Icc a n, f i) := by
    unfold G
    rw [Ico_add_one_right_eq_Icc, ← sum_Ico_add_eq_sum_Icc (mem_Ico.mp hn).1]
    ring
  rw [← sum_Ico_add_eq_sum_Icc hab, sum_congr rfl he, sum_sub_distrib, sum_Ico_sub G hab,
    ← sum_Ico_add_eq_sum_Icc hab]
  have ha : G a = 0 := by simp [G]
  rw [ha]
  unfold G
  ring

lemma BV.abel (hz : BV a b z B V) (hab : a ≤ b) (hH : 0 ≤ H)
    {f : ℕ → ℂ} (hf : ∀ n ∈ Icc a b, ‖∑ i ∈ Icc a n, f i‖ ≤ H) :
    ‖∑ n ∈ Icc a b, z n * f n‖ ≤ (B + V) * H := by
  have hb := right_mem_Icc.mpr hab
  rw [abel_identity hab, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hz.size b hb) (hf b hb) (norm_nonneg _) ((norm_nonneg _).trans (hz.size b hb))
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hz.change hH))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf n (Ico_subset_Icc_self hn)) (norm_nonneg _)

theorem coeff_bound {U : ℕ} {M : ℝ} {z : ℕ → ℕ → ℂ} {p : Quad}
    (hB : 0 < B) (hz : CoeffBound U M B z) (hp : p ∈ tuples M) :
    BV ⌈(U : ℝ) / 2⌉₊ (3 * U) (coeff z p) (B ^ 4) (4 * B ^ 4) := by
  have h (m : ℕ) (hm : m ∈ radicalIndices M) :
      BV ⌈(U : ℝ) / 2⌉₊ (3 * U) (z m) B B :=
    ⟨hz.size m hm, (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
      (fun _ _ _ => norm_nonneg _)).trans (hz.change m hm)⟩
  obtain ⟨hl, hr⟩ := mem_product.mp hp
  obtain ⟨hi, hj⟩ := mem_product.mp hl
  obtain ⟨hk, hn⟩ := mem_product.mp hr
  have hleft := (h _ hi).mul (h _ hj) hB.le hB.le
  have hright := (h _ hk).mul (h _ hn) hB.le hB.le
  unfold coeff
  convert hleft.mul hright.conjugate (by positivity) (by positivity) using 1 <;> ring

end Chan.Cubic.Radical
