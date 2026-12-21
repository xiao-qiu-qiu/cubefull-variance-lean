import CubicGram
import CubicVdCLog
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
# The logarithmic Gram kernel on a short interval

The small differences are bounded by a reciprocal kernel, including the
diagonal. Beyond the first derivative range use the second derivative test.
-/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chan.Cubic.Gram
open Chan.Transition

variable {U : ℕ} {R t L c C ξ : ℝ} {J : Finset ℕ}

def decay (i j : ℕ) : ℝ := (1 + |(i : ℝ) - j|)⁻¹

private def offset (i j : ℕ) : ℕ :=
  if j ≤ i then 2 * (i - j) + 1 else 2 * (j - i)

private lemma offset_injective (i : ℕ) : Function.Injective (offset i) := by
  intro j k h
  unfold offset at h
  split_ifs at h <;> omega

private lemma row (hR : 1 ≤ R) (hUR : (U : ℝ) ≤ R) (hJ : J ⊆ band U)
    {i : ℕ} (hi : i ∈ J) :
    (∑ j ∈ J, decay i j) ≤ 4 * (1 + Real.log R) := by
  have hR' := zero_lt_one.trans_le hR
  have hmaps (j : ℕ) (hj : j ∈ J) : offset i j ∈ Icc 1 ⌊2 * R⌋₊ := by
    have h₁ := mem_Ico.mp (hJ hi)
    have h₂ := mem_Ico.mp (hJ hj)
    have h : offset i j ∈ Icc 1 (2 * U) := by
      rw [mem_Icc]
      unfold offset
      split <;> omega
    exact Icc_subset_Icc le_rfl (Nat.le_floor (by push_cast; linarith : ((2 * U : ℕ) : ℝ) ≤ 2 * R)) h
  have hb (j : ℕ) (hj : j ∈ J) : decay i j ≤ 2 * (offset i j : ℝ)⁻¹ := by
    have ho : 0 < (offset i j : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (hmaps j hj)).1
    rw [decay, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) ho, one_mul]
    unfold offset
    split
    · rename_i h
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h]
      push_cast
      linarith only [le_abs_self ((i : ℝ) - j)]
    · rename_i h
      rw [Nat.cast_mul, Nat.cast_sub (le_of_not_ge h)]
      push_cast
      linarith only [neg_le_abs ((i : ℝ) - j)]
  have hh := harmonic_floor_le_one_add_log (2 * R) (by linarith)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  rw [Real.log_mul (by norm_num) hR'.ne'] at hh
  calc
    _ ≤ ∑ k ∈ Icc 1 ⌊2 * R⌋₊, 2 * (k : ℝ)⁻¹ := by
      refine sum_le_sum_of_injOn (offset i) (offset_injective i).injOn ?_ hb (by intros; positivity)
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      exact hmaps j hj
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [hh, Real.log_nonneg hR, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma weighted_decay (hR : 1 ≤ R) (hUR : (U : ℝ) ≤ R) (hJ : J ⊆ band U)
    (w : ℕ → ℝ) :
    (∑ i ∈ J, ∑ j ∈ J, w i * w j * decay i j) ≤
      (∑ i ∈ J, w i ^ 2) * (4 * (1 + Real.log R)) := by
  have hp (i j : ℕ) : w i * w j * decay i j ≤
      (w i ^ 2 * decay i j + w j ^ 2 * decay j i) / 2 := by
    have hsymm : decay j i = decay i j := by unfold decay; rw [abs_sub_comm]
    rw [hsymm, ← add_mul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (w i - w j)])
      (by unfold decay; positivity)
  have hswap : (∑ i ∈ J, ∑ j ∈ J, w j ^ 2 * decay j i) =
      ∑ i ∈ J, ∑ j ∈ J, w i ^ 2 * decay i j := sum_comm
  refine (sum_le_sum (s := J) fun i _ => sum_le_sum (s := J) fun j _ => hp i j).trans ?_
  simp only [← sum_div, sum_add_distrib, hswap, add_self_div_two]
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (row hR hUR hJ hi) (sq_nonneg _)

private lemma dir_abs (ξ r a b : ℝ) : ‖dir ξ r a b‖ = ‖dir ξ |r| a b‖ := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  rw [abs_of_nonpos hr]
  simp only [dir, mul_neg, neg_mul, exp_neg, ← map_sum, Complex.norm_conj]

private lemma log_pair (ξ i j : ℝ) (m : ℕ) :
    exponential (ξ * i * Real.log m) * conj (exponential (ξ * j * Real.log m)) =
      exponential (ξ * (i - j) * Real.log m) := by
  rw [← exp_neg, ← exp_add]
  congr 1
  ring

private lemma gap_one {i j : ℕ} (h : i ≠ j) : 1 ≤ |(i : ℝ) - j| := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have he : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith only [he, neg_le_abs ((i : ℝ) - j)]
  · have he : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith only [he, le_abs_self ((i : ℝ) - j)]

private lemma dir_count {X : ℝ} (hC : 0 < C) (hX : 0 < X) (ξ c r : ℝ) :
    ‖dir ξ r (c * X) (C * X)‖ ≤ C * X := by
  unfold dir
  refine (norm_sum_le _ _).trans ?_
  simp only [exp_norm, sum_const, nsmul_eq_mul, mul_one, lattice, Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (mul_pos hC hX).le)

private lemma small_gap {d X : ℝ} (hd : 1 ≤ d) (hX : 0 < X) :
    X / d ≤ 2 * (X * (1 + d)⁻¹) := by
  have hd' := zero_lt_one.trans_le hd
  rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ hd' (by positivity)]
  nlinarith

private lemma large_gap {d X : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (hd : 0 < d)
    (hdX : c / (2 * ξ) * X < d) (hdt : d ≤ t ^ 4) :
    Real.sqrt d + X / Real.sqrt d ≤ (1 + 2 * ξ / c) * t ^ 2 := by
  have hs : Real.sqrt d ≤ t ^ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨sq_nonneg _, hdt.trans_eq (by ring)⟩
  have hX : X ≤ 2 * ξ / c * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hdX
    linarith
  have hu : X / Real.sqrt d ≤ 2 * ξ / c * Real.sqrt d := by
    rw [div_le_iff₀ (by positivity), mul_assoc, Real.mul_self_sqrt hd.le]
    exact hX
  refine (add_le_add le_rfl hu).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- The reciprocal part includes coincident rows. The second term is uniform over
all pairs at distance at most t⁴. -/
theorem envelope (hc : 0 < c) (hC : c ≤ C) (hξ : 0 < ξ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (X t : ℝ) (i j : ℕ), 0 < X → |(i : ℝ) - j| ≤ t ^ 4 →
      ‖∑ m ∈ lattice (c * X) (C * X), exponential (ξ * i * Real.log m) *
        conj (exponential (ξ * j * Real.log m))‖ ≤ A * (X * decay i j + t ^ 2) := by
  have hC' := hc.trans_le hC
  let B := 8 * (C ^ 2 / c ^ 2) * max (Real.sqrt ξ) (C / Real.sqrt ξ)
  have hB : 0 < B := by unfold B; positivity
  let A := max C (max (2 * (C / ξ)) (B * (1 + 2 * ξ / c)))
  have hAC : C ≤ A := le_max_left _ _
  have hAl : 2 * (C / ξ) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAh : B * (1 + 2 * ξ / c) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hA := hC'.trans_le hAC
  refine ⟨A, hA, ?_⟩
  intro X t i j hX hdt
  simp_rw [log_pair]
  change ‖dir ξ ((i : ℝ) - j) (c * X) (C * X)‖ ≤ _
  rw [dir_abs]
  by_cases hij : i = j
  · subst j
    simp only [decay, sub_self, abs_zero, add_zero, inv_one, mul_one]
    exact (dir_count hC' hX ξ c 0).trans
      (mul_le_mul hAC (le_add_of_nonneg_right (sq_nonneg t)) hX.le hA.le)
  have hd := gap_one hij
  have hd' := zero_lt_one.trans_le hd
  have ha : c * X ≤ ((⌊c * X⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hb := Nat.floor_le (mul_pos hC' hX).le
  rw [dir, lattice, ← Icc_add_one_left_eq_Ioc]
  rcases le_or_gt |(i : ℝ) - j| (c / (2 * ξ) * X) with hsmall | hlarge
  · refine (vdc_log_first hc hC hξ hX hd' ha hb hsmall).trans ?_
    calc
      _ ≤ C / ξ * (2 * (X * decay i j)) :=
        mul_le_mul_of_nonneg_left (small_gap hd hX) (by positivity)
      _ = 2 * (C / ξ) * (X * decay i j) := by ring
      _ ≤ _ := mul_le_mul hAl (le_add_of_nonneg_right (sq_nonneg t))
        (by unfold decay; positivity) hA.le
  · refine (vdc_log hc hC hξ hX hd' ha hb).trans ?_
    calc
      _ ≤ B * ((1 + 2 * ξ / c) * t ^ 2) :=
        mul_le_mul_of_nonneg_left (large_gap hc hξ hd' hlarge hdt) hB.le
      _ = B * (1 + 2 * ξ / c) * t ^ 2 := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul hAh (le_add_of_nonneg_left (by unfold decay; positivity))
        (sq_nonneg _) hA.le

private lemma majorant_sum {A : ℝ} (hA : 0 < A) (hR : 1 ≤ R)
    (hUR : (U : ℝ) ≤ R) (hJ : J ⊆ band U) (w : ℕ → ℝ) (L t : ℝ) :
    (∑ i ∈ J, ∑ j ∈ J, w i * w j * (A * (L ^ 2 * decay i j + t ^ 2))) ≤
      A * (L ^ 2 * ((∑ i ∈ J, w i ^ 2) * (4 * (1 + Real.log R))) +
        t ^ 2 * (∑ i ∈ J, w i) ^ 2) := by
  calc
    _ = A * (L ^ 2 * (∑ i ∈ J, ∑ j ∈ J, w i * w j * decay i j) +
          t ^ 2 * (∑ i ∈ J, w i) ^ 2) := by
      rw [sq (∑ i ∈ J, w i), sum_mul_sum]
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (weighted_decay hR hUR hJ w) (sq_nonneg L)) le_rfl) hA.le

private lemma form_cost {H Q W : ℝ} (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hW : 0 ≤ W)
    (hL : 0 < L) (ht : 1 ≤ t) :
    L ^ 2 * (Q * H) + t ^ 2 * W ^ 2 ≤ H * (L * Real.sqrt Q + t * W) ^ 2 := by
  have hp := zero_lt_one.trans_le ht
  calc
    _ = H * (L * Real.sqrt Q) ^ 2 + (t * W) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hQ, mul_pow]
      ring
    _ ≤ H * (L * Real.sqrt Q) ^ 2 + H * (t * W) ^ 2 :=
      add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) hH)
    _ ≤ _ := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hH)
      nlinarith only [show 0 ≤ L * Real.sqrt Q * (t * W) by positivity]

/-- Weighted Gram form on the full product interval of scale L². -/
theorem form (hc : 0 < c) (hC : c ≤ C) (hξ : 0 < ξ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (U : ℕ) (R L t : ℝ), 1 ≤ R → (U : ℝ) ≤ R → 0 < L → 1 ≤ t →
      ∀ J ⊆ band U, (∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ t ^ 4) →
      ∀ w : ℕ → ℝ, (∀ i ∈ J, 0 ≤ w i) →
        (∑ i ∈ J, ∑ j ∈ J, w i * w j *
          ‖∑ m ∈ lattice (c ^ 2 * L ^ 2) (C ^ 2 * L ^ 2), exponential (ξ * i * Real.log m) *
            conj (exponential (ξ * j * Real.log m))‖) ≤
          D * (1 + Real.log R) *
            (L * Real.sqrt (∑ i ∈ J, w i ^ 2) + t * ∑ i ∈ J, w i) ^ 2 := by
  obtain ⟨A, hA, hb⟩ := envelope (pow_pos hc 2) (pow_le_pow_left₀ hc.le hC 2) hξ
  refine ⟨4 * A, by positivity, ?_⟩
  intro U R L t hR hUR hL ht J hJ hd w hw
  have hH : 1 ≤ 4 * (1 + Real.log R) := by linarith [Real.log_nonneg hR]
  calc
    _ ≤ ∑ i ∈ J, ∑ j ∈ J, w i * w j * (A * (L ^ 2 * decay i j + t ^ 2)) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      exact mul_le_mul_of_nonneg_left (hb _ _ i j (by positivity) (hd i hi j hj))
        (mul_nonneg (hw i hi) (hw j hj))
    _ ≤ _ := by
      refine (majorant_sum hA hR hUR hJ w L t).trans ?_
      have hcost := form_cost hH (show 0 ≤ ∑ i ∈ J, w i ^ 2 by positivity)
        (sum_nonneg hw) hL ht
      exact (mul_le_mul_of_nonneg_left hcost hA.le).trans_eq (by ring)

end Chan.Cubic.Gram
