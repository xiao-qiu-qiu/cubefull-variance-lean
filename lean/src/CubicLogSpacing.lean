import CubicGramCoeff

/-!
# Logarithmic spacing on the product interval

An upper endpoint controls the inverse spacing. The ratio of the endpoints
controls the phase diameter, with no dependence on L.
-/

noncomputable section
namespace Chan.Cubic

private lemma dp_log_lower {x y T : ℝ} (hx : 0 < x) (hy : 0 < y) (hT : x ≤ T) :
    x - y ≤ T * |Real.log x - Real.log y| := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x (y / x) 1, mul_div_cancel₀ _ hx.ne', mul_one] at hh
  calc
    _ ≤ x * (Real.log x - Real.log y) := by linarith only [hh]
    _ ≤ x * |Real.log x - Real.log y| := mul_le_mul_of_nonneg_left (le_abs_self _) hx.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hT (abs_nonneg _)

lemma dir_log_sep {T ξ : ℝ} (hξ : 0 < ξ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ T) (hy' : y ≤ T) :
    ξ / T * |x - y| ≤ |ξ * Real.log x - ξ * Real.log y| := by
  rw [← mul_sub, abs_mul, abs_of_pos hξ, div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hξ.le
  rw [div_le_iff₀ (hx.trans_le hx'), mul_comm _ T]
  refine abs_le.mpr ⟨?_, dp_log_lower hx hy hx'⟩
  have h := dp_log_lower hy hx hy'
  rw [abs_sub_comm] at h
  linarith only [h]

lemma dir_log_span {c C L ξ : ℝ} {p : ℕ} (hc : 0 < c) (hC : 0 < C)
    (hL : 0 < L) (hξ : 0 < ξ) (hsmall : (p : ℝ) * ξ * Real.log (C / c) ≤ 1 / 2)
    (i : ℕ) (hi : i ∈ lattice (c ^ p * L ^ p) (C ^ p * L ^ p))
    (j : ℕ) (hj : j ∈ lattice (c ^ p * L ^ p) (C ^ p * L ^ p)) :
    |ξ * Real.log i - ξ * Real.log j| ≤ 1 / 2 := by
  have hb (n : ℕ) (hn : n ∈ lattice (c ^ p * L ^ p) (C ^ p * L ^ p)) :
      ξ * Real.log (c ^ p * L ^ p) ≤ ξ * Real.log n ∧
      ξ * Real.log n ≤ ξ * Real.log (C ^ p * L ^ p) := by
    obtain ⟨hn0, hl, hu⟩ := dp_lattice_bounds hn
    exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hl.le) hξ.le,
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hu) hξ.le⟩
  have hw : ξ * Real.log (C ^ p * L ^ p) - ξ * Real.log (c ^ p * L ^ p) ≤ 1 / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    rw [Real.log_div hC.ne' hc.ne'] at hsmall
    linarith only [hsmall]
  obtain ⟨hi₁, hi₂⟩ := hb i hi
  obtain ⟨hj₁, hj₂⟩ := hb j hj
  exact abs_le.mpr ⟨by linarith only [hi₁, hj₂, hw], by linarith only [hj₁, hi₂, hw]⟩

/-- Absorb the harmonic loss uniformly, including empty product intervals. -/
theorem dir_spacing_cost {C ξ ε : ℝ} {p : ℕ} (hC : 0 < C) (hξ : 0 < ξ)
    (hε : 0 < ε) (hp : 0 < p) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N M : ℕ) (L : ℝ), 1 ≤ L → (M : ℝ) ≤ C ^ p * L ^ p →
      N + (ξ / (C ^ p * L ^ p))⁻¹ * (2 * (1 + Real.log M)) ≤
        D * L ^ ε * ((N : ℝ) + L ^ p) := by
  let α := ε / (p : ℝ)
  let B := C ^ p / ξ * (2 * (1 + C ^ ε / α))
  have hα : 0 < α := by unfold α; positivity
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro N M L hL hM
  have hL' := zero_lt_one.trans_le hL
  have h1 := Real.one_le_rpow hL hε.le
  have hlog : 1 + Real.log M ≤ (1 + C ^ ε / α) * L ^ ε := by
    rw [add_mul, one_mul]
    refine add_le_add h1 ((Real.log_le_rpow_div (Nat.cast_nonneg M) hα).trans ?_)
    refine (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hM hα.le) hα.le).trans_eq ?_
    rw [dp_scale_rpow hC hL' hp]
    ring
  calc
    _ ≤ N + (ξ / (C ^ p * L ^ p))⁻¹ * (2 * ((1 + C ^ ε / α) * L ^ ε)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity))
    _ = N + B * L ^ ε * L ^ p := by
      rw [inv_div]
      unfold B
      ring
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add (le_mul_of_one_le_left (by positivity) ?_) ?_
      · exact h1.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

end Chan.Cubic
