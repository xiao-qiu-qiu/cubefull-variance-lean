import TransKLKernel
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-!
# Weighted summation by parts on a lattice interval

The last auxiliary phase is free. It allows both endpoints of the
closed interval to be estimated with the same kernel bound.
-/

noncomputable section
open Finset

namespace Chan.Transition.KusminLandau

variable {a b : ℕ} {δ L : ℝ}

private lemma summation_by_parts (hab : a ≤ b) (w z u : ℕ → ℂ)
    (h : ∀ n ∈ Ico a b, u n * z (n + 1) = (u n + 1) * z n) :
    (∑ n ∈ Icc a b, w n * z n) =
      (w b * (u b + 1) * z b - w a * u a * z a) +
      ∑ n ∈ Ico a b, (w n * u n - w (n + 1) * u (n + 1)) * z (n + 1) := by
  let F (n : ℕ) := w n * u n * z n
  have hterm (n : ℕ) (hn : n ∈ Ico a b) :
      w n * z n = (F (n + 1) - F n) +
        (w n * u n - w (n + 1) * u (n + 1)) * z (n + 1) := by
    calc
      _ = w n * (u n * z (n + 1) - u n * z n) := by rw [h n hn]; ring
      _ = _ := by dsimp only [F]; ring
  rw [← sum_Ico_add_eq_sum_Icc hab, sum_congr rfl hterm, sum_add_distrib, sum_Ico_sub F hab]
  dsimp only [F]
  ring

private lemma norm_weighted_sub {v v' u u' : ℂ} {B : ℝ}
    (hv : ‖v‖ ≤ 1) (hd : ‖v - v'‖ ≤ L) (hu' : ‖u'‖ ≤ B) :
    ‖v * u - v' * u'‖ ≤ ‖u - u'‖ + L * B := by
  calc
    _ = ‖v * (u - u') + (v - v') * u'‖ := by ring_nf
    _ ≤ ‖v * (u - u')‖ + ‖(v - v') * u'‖ := norm_add_le _ _
    _ ≤ 1 * ‖u - u'‖ + L * B := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
        (mul_le_mul hd hu' (norm_nonneg _) ((norm_nonneg _).trans hd))
    _ = _ := by rw [one_mul]

private lemma norm_endpoint {v u z : ℂ} {B : ℝ}
    (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ B) (hz : ‖z‖ = 1) : ‖v * u * z‖ ≤ B := by
  rw [norm_mul, norm_mul, hz, mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans hu

/-- Discrete first derivative estimate for increasing increments modulo a fixed integer. -/
theorem sum_le (hab : a ≤ b) (hδ : 0 < δ) (hL : 0 ≤ L) (w z : ℕ → ℂ) (θ : ℕ → ℝ)
    (hw : ∀ n ∈ Icc a b, ‖w n‖ ≤ 1)
    (hd : ∀ n ∈ Ico a b, ‖w n - w (n + 1)‖ ≤ L)
    (hz : ∀ n, ‖z n‖ = 1)
    (hθ : ∀ n ∈ Icc a b, θ n ∈ Set.Icc δ (1 - δ))
    (hm : MonotoneOn θ (Icc a b : Finset ℕ))
    (hstep : ∀ n ∈ Ico a b, exponential (θ n) * z n = z (n + 1)) :
    ‖∑ n ∈ Icc a b, w n * z n‖ ≤ (1 + L * (Icc a b).card) / δ := by
  let B := 1 / (4 * δ)
  let u (n : ℕ) := kernel (θ n)
  have ha : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := mem_Icc.mpr ⟨hab, le_rfl⟩
  have hu (n : ℕ) (hn : n ∈ Icc a b) : ‖u n‖ ≤ B := norm_kernel_le hδ (hθ n hn)
  have hub : ‖u b + 1‖ ≤ B := by
    rw [← show u b * exponential (θ b) = u b + 1 from kernel_mul_exp hδ (hθ b hb),
      norm_mul, norm_exponential, mul_one]
    exact hu b hb
  have hrec (n : ℕ) (hn : n ∈ Ico a b) : u n * z (n + 1) = (u n + 1) * z n := by
    rw [← hstep n hn, ← mul_assoc, show u n * exponential (θ n) = u n + 1 from
      kernel_mul_exp hδ (hθ n (Ico_subset_Icc_self hn))]
  have hvar : height (θ b) - height (θ a) ≤ B + B := by
    rw [← norm_kernel_sub hδ (hθ a ha) (hθ b hb) (hm ha hb hab)]
    exact (norm_sub_le _ _).trans (add_le_add (hu a ha) (hu b hb))
  have hint :
      (∑ n ∈ Ico a b, ‖(w n * u n - w (n + 1) * u (n + 1)) * z (n + 1)‖) ≤
        height (θ b) - height (θ a) + (Ico a b).card * (L * B) := by
    calc
      _ ≤ ∑ n ∈ Ico a b, (height (θ (n + 1)) - height (θ n) + L * B) := by
        refine sum_le_sum fun n hn => ?_
        have hn' := Ico_subset_Icc_self hn
        have hs : n + 1 ∈ Icc a b :=
          mem_Icc.mpr ⟨(mem_Ico.mp hn).1.trans (Nat.le_succ n), (mem_Ico.mp hn).2⟩
        rw [norm_mul, hz, mul_one, ← norm_kernel_sub hδ (hθ n hn') (hθ (n + 1) hs)
          (hm hn' hs (Nat.le_succ n))]
        exact norm_weighted_sub (hw n hn') (hd n hn) (hu (n + 1) hs)
      _ = _ := by
        rw [sum_add_distrib, sum_Ico_sub (fun n => height (θ n)) hab, sum_const, nsmul_eq_mul]
  rw [summation_by_parts hab w z u hrec]
  calc
    _ ≤ B + B + (B + B + (Ico a b).card * (L * B)) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_sub_le _ _).trans (add_le_add (norm_endpoint (hw b hb) hub (hz b))
          (norm_endpoint (hw a ha) (hu a ha) (hz a)))
      · exact (norm_sum_le _ _).trans (hint.trans (add_le_add hvar le_rfl))
    _ = (1 + L * (Ico a b).card / 4) / δ := by
      dsimp only [B]
      field_simp
      ring
    _ ≤ _ := by
      have hc : ((Ico a b).card : ℝ) ≤ (Icc a b).card := by
        exact_mod_cast card_le_card Ico_subset_Icc_self
      apply div_le_div_of_nonneg_right _ hδ.le
      have hpos : 0 ≤ L * (Ico a b).card := by positivity
      linarith [mul_le_mul_of_nonneg_left hc hL]

end Chan.Transition.KusminLandau
