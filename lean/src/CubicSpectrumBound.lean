import CubicZero

/-! A uniform bound for the entire finite spectral sum. -/

noncomputable section
open Finset
namespace Chan.Cubic

private lemma band_partition (f : ℕ → ℝ) (j : ℕ) :
    (∑ n ∈ range (2^j), f n) =
      f 0 + ∑ k ∈ range j, ∑ n ∈ band (2^k), f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,← add_assoc,← ih,band,sum_Ico_eq_sub _ (by omega)]
    rw [pow_succ',add_sub_cancel]

private def contraction : ℝ := ((2:ℝ)^((1:ℝ)/60000))⁻¹

private lemma contraction_pos : 0 < contraction := by unfold contraction; positivity

private lemma contraction_lt : contraction < 1 := by
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))

private lemma split_denom {J X : ℝ} (hj : 1 ≤ J) (hx : 0 ≤ X) (i : ℕ) :
    X / max J (((2:ℕ)^i:ℕ):ℝ) ^ ((1:ℝ)/30000) ≤
      X / J ^ ((1:ℝ)/60000) * contraction^i := by
  have hp := zero_lt_one.trans_le hj
  push_cast
  unfold contraction
  rw [inv_pow,← div_eq_mul_inv,← div_mul_eq_div_div]
  have ht : J^((1:ℝ)/60000) * ((2:ℝ)^((1:ℝ)/60000))^i ≤
      (max J (2^i))^((1:ℝ)/30000) := by
    rw [← Real.rpow_mul_natCast (by norm_num),mul_comm ((1:ℝ)/60000) (i:ℝ),
      Real.rpow_natCast_mul (by norm_num)]
    refine (mul_le_mul (Real.rpow_le_rpow hp.le (le_max_left J (2^i)) (by norm_num : (0:ℝ) ≤ 1/60000))
      (Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 2^i) (le_max_right J (2^i))
        (by norm_num : (0:ℝ) ≤ 1/60000)) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by positivity)]
    norm_num
  exact div_le_div_of_nonneg_left hx (by positivity) ht

theorem full_cost_bound (hm : AllMoments) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H B D h k : ℝ}, Large T H B D → 1 ≤ h → 1 ≤ k →
      ∀ N : ℕ, (∑ n ∈ range N, fullCost T H B D h k n) ≤
        C * (normalizer H B D h k / (T/H)^((1:ℝ)/60000)) := by
  obtain ⟨C,hC,h⟩ := Large.positive_bands hm
  have hp := sub_pos.mpr contraction_lt
  refine ⟨8192 + C * (1/(1-contraction)),by positivity,?_⟩
  intro T H B D x y hL hx hy N
  let f := fullCost T H B D x y
  let X := normalizer H B D x y
  let J := T/H
  have hj : 1 ≤ J := hL.joint
  have hj' := zero_lt_one.trans_le hj
  have hX : 0 ≤ X := hL.norm_nonneg x y
  obtain ⟨j,hjN⟩ := pow_unbounded_of_one_lt N (by decide : (1:ℕ)<2)
  have hsum : (∑ n ∈ range N, f n) ≤ ∑ n ∈ range (2^j), f n := by
    refine sum_le_sum_of_subset_of_nonneg (range_mono hjN.le) ?_
    intro n _ _
    unfold f fullCost cost
    positivity
  refine hsum.trans ?_
  rw [band_partition,add_mul]
  refine add_le_add ((hL.zero_cost hx hy).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hX (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hj (by norm_num))) (by norm_num)
  · have hs : (∑ i ∈ range j, contraction^i) ≤ 1 / (1-contraction) := by
      rw [le_div_iff₀ hp,geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg contraction_pos.le _)
    calc
      _ ≤ ∑ i ∈ range j, C * (X / J^((1:ℝ)/60000) * contraction^i) := by
        apply sum_le_sum
        intro i _
        exact (h hL hx hy (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) : 1 ≤ (2:ℕ)^i)).trans
          (mul_le_mul_of_nonneg_left (split_denom hj hX i) hC.le)
      _ = C * (∑ i ∈ range j, contraction^i) * (X/J^((1:ℝ)/60000)) := by
        rw [← Finset.mul_sum,← Finset.mul_sum]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC.le) (by positivity)

end Chan.Cubic
