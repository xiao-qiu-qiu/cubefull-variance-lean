import CubicRadicalQuad

/-!
# The quartic estimate for the two-term radical phase

The scale t = U^(1/22) turns the length bound into M ≤ K t¹⁰.
The reciprocal gap estimate then gives the required factor M t¹⁶.
-/

noncomputable section

namespace Chan.Cubic

private lemma radical_scale {K M t : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) (ht : 1 ≤ t)
    (hMt : M ≤ K * t ^ 10) :
    M ^ ((5 : ℝ) / 2) + M ^ ((7 : ℝ) / 2) / t ^ 9 ≤
      (K ^ 2 + K ^ 3) * t ^ 16 * M := by
  have hK' := zero_lt_one.trans_le hK
  have hM' := zero_lt_one.trans_le hM
  have ht' := zero_lt_one.trans_le ht
  have hs : Real.sqrt M ≤ K * t ^ 5 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, hMt.trans ?_⟩
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h5 : M ^ ((5 : ℝ) / 2) = M ^ 2 * Real.sqrt M := by
    rw [show (5 : ℝ) / 2 = (2 : ℕ) + 1 / 2 by norm_num,
      Real.rpow_add hM', Real.rpow_natCast, Real.sqrt_eq_rpow]
  have h7 : M ^ ((7 : ℝ) / 2) = M ^ 3 * Real.sqrt M := by
    rw [show (7 : ℝ) / 2 = (3 : ℕ) + 1 / 2 by norm_num,
      Real.rpow_add hM', Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [h5, h7, add_mul, add_mul]
  apply add_le_add
  · calc
      _ = M * (M * Real.sqrt M) := by ring
      _ ≤ M * (K * t ^ 10 * (K * t ^ 5)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hMt hs (by positivity) (by positivity)) hM'.le
      _ = K ^ 2 * t ^ 15 * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ht (by decide : 15 ≤ 16)) (sq_nonneg K)) hM'.le
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ = M * (M ^ 2 * Real.sqrt M) := by ring
      _ ≤ M * ((K * t ^ 10) ^ 2 * (K * t ^ 5)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hM'.le hMt 2) hs
          (by positivity) (by positivity)) hM'.le
      _ = _ := by ring

private lemma radical_log {K M δ X : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hX : 1 ≤ X)
    (hδ : 0 < δ) (hMX : M ≤ K * X) :
    (1 + Real.log M) ^ 2 ≤ (1 + Real.log K + 1 / (δ / 2)) ^ 2 * X ^ δ := by
  have hk := zero_lt_one.trans_le hK
  have hx := zero_lt_one.trans_le hX
  have he : 0 < δ / 2 := by positivity
  have hlog := Real.log_le_log (zero_lt_one.trans_le hM) hMX
  rw [Real.log_mul hk.ne' hx.ne'] at hlog
  have hXδ := Real.one_le_rpow hX he.le
  have hK0 := Real.log_nonneg hK
  have hM0 := Real.log_nonneg hM
  have h1 : 1 + Real.log M ≤ (1 + Real.log K + 1 / (δ / 2)) * X ^ (δ / 2) := by
    rw [add_mul, one_div_mul_eq_div]
    refine le_trans ?_ (add_le_add
      (le_mul_of_one_le_right (by positivity : 0 ≤ 1 + Real.log K) hXδ)
      (Real.log_le_rpow_div hx.le he))
    linarith only [hlog]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le, show δ / 2 * (↑(2 : ℕ) : ℝ) = δ by norm_num] at h2
  exact h2

/-- Fourth moment with the cubic correction and complex coefficients of bounded variation. -/
theorem radical_fourth : RadicalFourth := by
  intro ξ K δ hξ hK hδ
  obtain ⟨D, hD, hd⟩ := Radical.fourth_raw hξ hK
  let C := D * (1 + Real.log K + 1 / (δ / 2)) ^ 2 * (K ^ 2 + K ^ 3)
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro U M B z hU hM hsize hB hz
  have hU' : 1 ≤ (U : ℝ) := by exact_mod_cast hU
  have hu := zero_lt_one.trans_le hU'
  have hm := zero_lt_one.trans_le hM
  have hk := zero_lt_one.trans_le hK
  let t := (U : ℝ) ^ ((1 : ℝ) / 22)
  have ht : 1 ≤ t := Real.one_le_rpow hU' (by norm_num)
  have he (n : ℕ) : t ^ n = (U : ℝ) ^ ((1 : ℝ) / 22 * n) :=
    (Real.rpow_mul_natCast hu.le _ n).symm
  have ht22 : t ^ 22 = (U : ℝ) := by rw [he]; norm_num
  have ht16 : t ^ 16 = (U : ℝ) ^ ((8 : ℝ) / 11) := by rw [he]; norm_num
  have hMt : M ≤ K * t ^ 10 := by rw [he]; norm_num; exact hsize
  have hMU : M ≤ K * U :=
    hsize.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le hU' (by norm_num)) hk.le)
  have hlog := radical_log hK hM hU' hδ hMU
  have hscale := radical_scale hK hM ht hMt
  refine (hd U t M B z ht ht22 hM hMt hB hz).trans ?_
  rw [ht22]
  rw [ht16] at hscale
  calc
    _ ≤ D * U * B ^ 4 * ((1 + Real.log K + 1 / (δ / 2)) ^ 2 * (U : ℝ) ^ δ) *
        ((K ^ 2 + K ^ 3) * (U : ℝ) ^ ((8 : ℝ) / 11) * M) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlog (by positivity)) hscale
        (by positivity) (by positivity)
    _ = C * (U : ℝ) ^ δ * (U : ℝ) ^ ((8 : ℝ) / 11) * (U * M) * B ^ 4 := by
      unfold C
      ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end Chan.Cubic
