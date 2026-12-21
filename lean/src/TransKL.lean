import TransKLSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Max

/-!
# Weighted Kusmin–Landau first derivative test

Apply the mean value theorem separately to each lattice step. The upper
edge of the strip supplies a terminal increment for summation by parts.
-/

noncomputable section
open Finset

namespace Chan.Transition

private lemma phase_increments {a b : ℕ} {f f' : ℝ → ℝ} {k : ℤ} {δ : ℝ}
    (hδ : δ ≤ 1 / 2)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) b,
      HasDerivAt f (f' x) x ∧ (k : ℝ) + δ ≤ f' x ∧ f' x ≤ k + 1 - δ)
    (hm : MonotoneOn f' (Set.Icc (a : ℝ) b)) :
    ∃ θ : ℕ → ℝ, (∀ n ∈ Icc a b, θ n ∈ Set.Icc δ (1 - δ)) ∧
      MonotoneOn θ (Icc a b : Finset ℕ) ∧
      ∀ n ∈ Ico a b, exponential (θ n) * exponential (f n) = exponential (f (n + 1 : ℕ)) := by
  let θ (n : ℕ) := if n < b then f (n + 1 : ℕ) - f n - k else 1 - δ
  have hpoint (n : ℕ) (hn : n ∈ Ico a b) :
      ∃ x ∈ Set.Ioo (n : ℝ) (n + 1 : ℕ), x ∈ Set.Icc (a : ℝ) b ∧ θ n = f' x - k := by
    obtain ⟨hna, hnb⟩ := mem_Ico.mp hn
    have hsub : Set.Icc (n : ℝ) (n + 1 : ℕ) ⊆ Set.Icc (a : ℝ) b :=
      Set.Icc_subset_Icc (Nat.cast_le.mpr hna) (Nat.cast_le.mpr (Nat.succ_le_of_lt hnb))
    have hlt : (n : ℝ) < (n + 1 : ℕ) := Nat.cast_lt.mpr (Nat.lt_succ_self n)
    obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t ht => (hf t (hsub ht)).1.continuousAt.continuousWithinAt)
      (fun t ht => (hf t (hsub (Set.Ioo_subset_Icc_self ht))).1)
    rw [show ((n + 1 : ℕ) : ℝ) - n = 1 by push_cast; ring, div_one] at heq
    refine ⟨x, hx, hsub (Set.Ioo_subset_Icc_self hx), ?_⟩
    simp only [θ, ite_eq_left hnb, heq]
  have hstrip (n : ℕ) (hn : n ∈ Icc a b) : θ n ∈ Set.Icc δ (1 - δ) := by
    by_cases hnb : n < b
    · obtain ⟨x, _, hx, heq⟩ := hpoint n (mem_Ico.mpr ⟨(mem_Icc.mp hn).1, hnb⟩)
      obtain ⟨hl, hu⟩ := (hf x hx).2
      rw [heq]
      exact ⟨by linarith, by linarith⟩
    · simp only [θ, ite_eq_right hnb]
      exact ⟨by linarith, le_rfl⟩
  refine ⟨θ, hstrip, ?_, ?_⟩
  · intro i hi j hj hij
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    by_cases hjb : j < b
    · obtain ⟨x, hx, hx', hei⟩ := hpoint i
        (mem_Ico.mpr ⟨(mem_Icc.mp hi).1, hij.trans hjb⟩)
      obtain ⟨y, hy, hy', hej⟩ := hpoint j (mem_Ico.mpr ⟨(mem_Icc.mp hj).1, hjb⟩)
      have hgap : ((i + 1 : ℕ) : ℝ) ≤ j := Nat.cast_le.mpr (Nat.succ_le_of_lt hij)
      have hxy := hx.2.le.trans (hgap.trans hy.1.le)
      rw [hei, hej]
      exact sub_le_sub (hm hx' hy' hxy) le_rfl
    · rw [show θ j = 1 - δ from ite_eq_right hjb]
      exact (hstrip i hi).2
  · intro n hn
    simp only [θ, ite_eq_left (mem_Ico.mp hn).2]
    exact KusminLandau.exponential_step _ _ _

/-- Weighted first derivative test for a monotone derivative in one integer strip. -/
theorem kl_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (f f' w : ℝ → ℝ) (k : ℤ) (δ L : ℝ),
      0 < δ → δ ≤ 1 / 2 → 0 ≤ L →
      (∀ i ∈ S, ∀ j ∈ S, ∀ n : ℕ, i ≤ n → n ≤ j → n ∈ S) →
      (∀ i ∈ S, |w (i : ℝ)| ≤ 1) →
      (∀ i ∈ S, ∀ j ∈ S, |w (i : ℝ) - w (j : ℝ)| ≤ L * |(i : ℝ) - j|) →
      (∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ Set.Icc (i : ℝ) j,
        HasDerivAt f (f' x) x ∧ (k : ℝ) + δ ≤ f' x ∧ f' x ≤ k + 1 - δ) →
      (∀ i ∈ S, ∀ j ∈ S, MonotoneOn f' (Set.Icc (i : ℝ) j)) →
      ‖∑ n ∈ S, (w (n : ℝ) : ℂ) * exponential (f (n : ℝ))‖ ≤
        C * (1 + L * S.card) / δ := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro S f f' w k δ L hδ hhalf hL hconv hw hLip hf hm
  rw [one_mul]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [sum_empty, norm_zero]
    positivity
  let a := S.min' hS
  let b := S.max' hS
  have ha : a ∈ S := S.min'_mem hS
  have hb : b ∈ S := S.max'_mem hS
  have hab : a ≤ b := S.min'_le_max' hS
  have hI : S = Icc a b := by
    ext n
    rw [mem_Icc]
    exact ⟨fun hn => ⟨S.min'_le n hn, S.le_max' n hn⟩,
      fun hn => hconv a ha b hb n hn.1 hn.2⟩
  obtain ⟨θ, hstrip, hmono, hstep⟩ := phase_increments hhalf (hf a ha b hb) (hm a ha b hb)
  rw [hI] at hw hLip ⊢
  refine KusminLandau.sum_le hab hδ hL (fun n => (w n : ℂ)) (fun n => exponential (f n)) θ
    ?_ ?_ (fun n => KusminLandau.norm_exponential _) hstrip hmono hstep
  · intro n hn
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hw n hn
  · intro n hn
    have hs : n + 1 ∈ Icc a b :=
      mem_Icc.mpr ⟨(mem_Ico.mp hn).1.trans (Nat.le_succ n), (mem_Ico.mp hn).2⟩
    have h := hLip n (Ico_subset_Icc_self hn) (n + 1) hs
    rw [show (n : ℝ) - (n + 1 : ℕ) = -1 by push_cast; ring, abs_neg, abs_one, mul_one] at h
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h

end Chan.Transition
