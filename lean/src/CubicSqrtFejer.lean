import CubicLogSum
import TransFresnelCells

/-!
# A discrete Fejér majorant for four square roots

Sample the square root sum on a grid of mesh 1 / (4 √M). The square of a
geometric sum is nonnegative, and its expansion gives the triangular weights
as the exact multiplicities of differences of two grid indices.
-/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chan.Cubic
open Chan.Transition

/-- The signed difference of two sums of square roots. -/
def sqrtGap (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  Real.sqrt p.1.1 + Real.sqrt p.1.2 - Real.sqrt p.2.1 - Real.sqrt p.2.2

namespace SqrtSpacing

def coord (M x : ℝ) : ℝ := Real.sqrt x / (4 * Real.sqrt M)

def wave (s : Finset ℕ) (M k : ℝ) : ℂ :=
  ∑ m ∈ s, exponential (k * coord M m)

private lemma sum_sq {α : Type} (s : Finset α) (f : α → ℝ) :
    ((‖∑ i ∈ s, exponential (f i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ s ×ˢ s, exponential (f p.1 - f p.2) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, sum_product]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [sub_eq_add_neg, exp_add, exp_neg]

private lemma wave_fourth (s : Finset ℕ) (M k : ℝ) :
    ((‖wave s M k‖ ^ 4 : ℝ) : ℂ) =
      ∑ p ∈ (s ×ˢ s) ×ˢ (s ×ˢ s), exponential (k * (sqrtGap p / (4 * Real.sqrt M))) := by
  let f (p : ℕ × ℕ) := k * coord M p.1 + k * coord M p.2
  have he : wave s M k ^ 2 = ∑ p ∈ s ×ˢ s, exponential (f p) := by
    rw [sq, wave, sum_mul_sum, sum_product]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (exp_add _ _).symm
  rw [show ‖wave s M k‖ ^ 4 = ‖wave s M k ^ 2‖ ^ 2 by rw [norm_pow]; ring, he, sum_sq]
  refine sum_congr rfl fun p _ => ?_
  congr 1
  unfold f coord sqrtGap
  ring

private lemma fejer_identity (s : Finset ℕ) (M : ℝ) (N : ℕ) :
    (∑ p ∈ (s ×ˢ s) ×ˢ (s ×ˢ s),
      ‖∑ k ∈ range N, exponential (k * (sqrtGap p / (4 * Real.sqrt M)))‖ ^ 2) =
    ∑ k ∈ range N, ∑ l ∈ range N, ‖wave s M ((k : ℝ) - l)‖ ^ 4 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, sum_sq, wave_fourth]
  rw [sum_comm, sum_product]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun p _ => ?_
  rw [sub_mul]

private lemma major_arc {N : ℕ} {x : ℝ} (hx : ∀ k ∈ range N, |k * x| ≤ 1 / 16) :
    ((N : ℝ) / 2) ^ 2 ≤ ‖∑ k ∈ range N, exponential (k * x)‖ ^ 2 := by
  have hb (k : ℕ) (hk : k ∈ range N) : ‖exponential (k * x) - 1‖ ≤ 1 / 2 := by
    have he : exponential 0 = 1 := by simp [exponential]
    have h := Fresnel.phase_sub_le (k * x) 0
    rw [sub_zero, he] at h
    exact h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_le_four (by norm_num))
      (hx k hk) (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have hh := (norm_sum_le _ _).trans (sum_le_sum hb)
  rw [sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
    mul_one] at hh
  have hl := norm_sub_norm_le (N : ℂ) (∑ k ∈ range N, exponential (k * x))
  rw [Complex.norm_natCast, norm_sub_rev] at hl
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hl, hh]) _

private lemma difference_sum (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x) (he : ∀ x, g (-x) = g x)
    (N : ℕ) :
    (∑ k ∈ range N, ∑ l ∈ range N, g ((k : ℝ) - l)) ≤
      2 * N * ∑ k ∈ range N, g k := by
  calc
    _ ≤ ∑ _k ∈ range N, ((∑ d ∈ range N, g d) + ∑ d ∈ range N, g d) := by
      refine sum_le_sum fun k hk => ?_
      have hk' := mem_range.mp hk
      rw [← sum_filter_add_sum_filter_not (range N) (fun l => l ≤ k)]
      apply add_le_add
      · refine sum_le_sum_of_injOn (fun l => k - l) ?_ ?_ ?_ (fun _ _ _ => hg _)
        · intro i hi j hj hij
          change k - i = k - j at hij
          have hi' := (mem_filter.mp hi).2
          have hj' := (mem_filter.mp hj).2
          omega
        · intro d hd
          obtain ⟨l, _, rfl⟩ := mem_image.mp hd
          exact mem_range.mpr ((Nat.sub_le _ _).trans_lt hk')
        · intro l hl
          rw [Nat.cast_sub (mem_filter.mp hl).2]
      · refine sum_le_sum_of_injOn (fun l => l - k) ?_ ?_ ?_ (fun _ _ _ => hg _)
        · intro i hi j hj hij
          change i - k = j - k at hij
          have hi' := (mem_filter.mp hi).2
          have hj' := (mem_filter.mp hj).2
          omega
        · intro d hd
          obtain ⟨l, hl, rfl⟩ := mem_image.mp hd
          exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp (mem_filter.mp hl).1))
        · intro l hl
          rw [Nat.cast_sub (le_of_not_ge (mem_filter.mp hl).2),
            ← neg_sub ((l : ℝ)) k, he]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- Each close quadruple contributes at least N²/4 to the positive kernel. -/
theorem fejer (s : Finset ℕ) {M δ : ℝ} {N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hs : ∀ k ∈ range N, (k : ℝ) * δ ≤ Real.sqrt M / 4) :
    ((((s ×ˢ s) ×ˢ (s ×ˢ s)).filter fun p => |sqrtGap p| ≤ δ).card : ℝ) * N ≤
      8 * ∑ k ∈ range N, ‖wave s M k‖ ^ 4 := by
  let Q := (s ×ˢ s) ×ˢ (s ×ˢ s)
  let H := Q.filter fun p => |sqrtGap p| ≤ δ
  let f (p : (ℕ × ℕ) × (ℕ × ℕ)) :=
    ‖∑ k ∈ range N, exponential (k * (sqrtGap p / (4 * Real.sqrt M)))‖ ^ 2
  have hm (p : (ℕ × ℕ) × (ℕ × ℕ)) (hp : p ∈ H) : ((N : ℝ) / 2) ^ 2 ≤ f p := by
    apply major_arc
    intro k hk
    rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (by positivity : 0 < 4 * Real.sqrt M),
      ← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (mem_filter.mp hp).2 (Nat.cast_nonneg _)).trans
      ((hs k hk).trans_eq (by ring))
  have he (x : ℝ) : ‖wave s M (-x)‖ ^ 4 = ‖wave s M x‖ ^ 4 := by
    simp only [wave, neg_mul, exp_neg, ← map_sum, Complex.norm_conj]
  have hbound : (H.card : ℝ) * ((N : ℝ) / 2) ^ 2 ≤
      2 * N * ∑ k ∈ range N, ‖wave s M k‖ ^ 4 := by
    calc
      _ = ∑ _p ∈ H, ((N : ℝ) / 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ H, f p := sum_le_sum hm
      _ ≤ ∑ p ∈ Q, f p := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := (fejer_identity s M N).trans_le
        (difference_sum (fun x => ‖wave s M x‖ ^ 4) (by intro; positivity) he N)
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hN : 0 < (N : ℝ))).mp
  change (H.card : ℝ) * N * N ≤ _
  linarith only [hbound]

end SqrtSpacing
end Chan.Cubic
