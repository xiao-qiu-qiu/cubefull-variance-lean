import CubicPolyDefs

/-!
# Aggregating the quartic radical estimate

The dyadic fibers of the positive spectrum are disjoint. On each fiber
the coefficient is extended by zero to the closed radical interval, so the
same bound controls its size and its variation. The quartic normalization
then cancels the full factor U M.
-/

noncomputable section
open Finset
namespace Chan.Cubic
open Transition

private def padded (s : Finset ℕ) (z : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  if m ∈ s then z m n else 0

private lemma padded_wave {s : Finset ℕ} {M : ℝ} (hs : s ⊆ radicalIndices M)
    (ξ : ℝ) (z : ℕ → ℕ → ℂ) (n : ℕ) :
    (∑ m ∈ s, z m n * exponential (radicalPhase ξ m n)) =
      radicalWave ξ M (padded s z) n := by
  rw [radicalWave]
  conv_lhs => rw [← filter_mem_eq_of_subset hs, sum_filter]
  simp only [padded, ite_mul, zero_mul]

private lemma padded_coeff {U : ℕ} {K B M : ℝ} {z : ℕ → ℕ → ℂ} {s : Finset ℕ}
    (hU : 0 < (U : ℝ)) (hM : 0 < M) (hB : 0 < B) (hz : SpectralCoeff K B U z)
    (hs : s ⊆ spectrumSet K U) :
    CoeffBound U M (B / ((U : ℝ) * M) ^ ((1 : ℝ) / 4)) (padded s z) := by
  have hb (m : ℕ) (hm : m ∈ radicalIndices M) :
      B / ((U : ℝ) * m) ^ ((1 : ℝ) / 4) ≤ B / ((U : ℝ) * M) ^ ((1 : ℝ) / 4) := by
    have hMm := Nat.ceil_le.mp (mem_Icc.mp hm).1
    exact div_le_div_of_nonneg_left hB.le (by positivity)
      (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hMm hU.le) (by norm_num))
  constructor
  · intro m hm n hn
    by_cases h : m ∈ s
    · rw [padded, ite_eq_left h]
      exact (hz.size m (hs h) n hn).trans (hb m hm)
    · simp only [padded, ite_eq_right h, norm_zero]
      positivity
  · intro m hm
    by_cases h : m ∈ s
    · simp only [padded, ite_eq_left h]
      exact (hz.change m (hs h)).trans (hb m hm)
    · simp only [padded, ite_eq_right h, sub_self, norm_zero, sum_const_zero]
      positivity

private lemma fiber_indices {K : ℝ} {U i : ℕ} :
    {m ∈ spectrumSet K U | Nat.log 2 m = i} ⊆ radicalIndices ((2 : ℝ) ^ i) := by
  intro m hm
  obtain ⟨hmem, rfl⟩ := mem_filter.mp hm
  have hm' : 1 ≤ m := (mem_Icc.mp hmem).1
  have h₁ : (2 : ℝ) ^ Nat.log 2 m ≤ m := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hm')
  have h₂ := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  rw [pow_succ'] at h₂
  exact mem_Icc.mpr ⟨Nat.ceil_le.mpr h₁, Nat.le_floor (by exact_mod_cast h₂)⟩

private lemma quartic_cancel {x : ℝ} (hx : 0 < x) (B : ℝ) :
    x * (B / x ^ ((1 : ℝ) / 4)) ^ 4 = B ^ 4 := by
  rw [div_pow, ← Real.rpow_mul_natCast hx.le,
    show (1 : ℝ) / 4 * (↑(4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, mul_div_cancel₀ _ hx.ne']

/-- Two applications of Cauchy give the cube of the number of pieces. -/
private lemma fourth_triangle (s : Finset ℕ) (f : ℕ → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, ‖f i‖ ^ 4 := by
  have cs (a : ℕ → ℝ) :
      (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
      sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) a
  have h := cs (fun i => ‖f i‖ ^ 2)
  simp only [← pow_mul, show 2 * 2 = 4 by decide] at h
  calc
    _ ≤ (∑ i ∈ s, ‖f i‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 4
    _ = ((∑ i ∈ s, ‖f i‖) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (cs (fun i => ‖f i‖)) 2
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

private lemma aggregate_fourth (s t : Finset ℕ) (f : ℕ → ℕ → ℂ) {X : ℝ}
    (h : ∀ i ∈ s, (∑ n ∈ t, ‖f i n‖ ^ 4) ≤ X) :
    (∑ n ∈ t, ‖∑ i ∈ s, f i n‖ ^ 4) ≤ (s.card : ℝ) ^ 4 * X := by
  refine (sum_le_sum (s := t) (fun n _ => fourth_triangle s (fun i => f i n))).trans ?_
  rw [← mul_sum, sum_comm]
  have hs := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

/-- The number of dyadic pieces is absorbed with any positive exponent. -/
private lemma piece_count {N : ℕ} {K X ε : ℝ} (hn : N ≠ 0) (hk : 1 ≤ K)
    (hx : 1 ≤ X) (hN : (N : ℝ) ≤ K * X) (hε : 0 < ε) :
    ((range (Nat.log 2 N + 1)).card : ℝ) ≤ (1 + 2 * K ^ ε / ε) * X ^ ε := by
  have hk' := zero_lt_one.trans_le hk
  have hx' := zero_lt_one.trans_le hx
  have hp : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hn
  have hl := (Real.log_le_log (by positivity) (hp.trans hN)).trans
    (Real.log_le_rpow_div (by positivity) hε)
  rw [Real.log_pow, Real.mul_rpow hk'.le hx'.le] at hl
  have htwo : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : (Nat.log 2 N : ℝ) ≤ 2 * (K ^ ε * X ^ ε / ε) := by
    linarith only [hl, mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))]
  rw [card_range, Nat.cast_add, Nat.cast_one]
  exact (add_le_add hlog (Real.one_le_rpow hx hε.le)).trans_eq (by ring)

/-- Sum the radical waves with the size and variation weights of the actual spectrum. -/
theorem radical_aggregate (h : RadicalFourth) : RadicalAggregate := by
  intro ξ K δ hξ hK hδ
  obtain ⟨C, hC, hfourth⟩ := h ξ K (δ / 2) hξ hK (half_pos hδ)
  let A := 1 + 2 * K ^ (δ / 8) / (δ / 8)
  refine ⟨max 1 (A ^ 4 * C), le_max_left _ _, ?_⟩
  intro U B z hU hB hz
  have hu : (1 : ℝ) ≤ U := Nat.one_le_cast.mpr hU
  have hu' := zero_lt_one.trans_le hu
  have hk := zero_lt_one.trans_le hK
  have hc := zero_lt_one.trans_le hC
  let X := K * (U : ℝ) ^ ((5 : ℝ) / 11)
  let N := ⌊X⌋₊
  let J := range (Nat.log 2 N + 1)
  let S (i : ℕ) := {m ∈ spectrumSet K U | Nat.log 2 m = i}
  let F (i n : ℕ) := ∑ m ∈ S i, z m n * exponential (radicalPhase ξ m n)
  have hx : 1 ≤ X := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hu (by norm_num))
  have hn : 1 ≤ N := Nat.le_floor (by simpa only [Nat.cast_one] using hx)
  have hnx : (N : ℝ) ≤ X := Nat.floor_le (zero_le_one.trans hx)
  have hj : (J.card : ℝ) ≤ A * (U : ℝ) ^ (δ / 8) := by
    have hnu : (N : ℝ) ≤ K * U := hnx.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le hu (by norm_num)) hk.le)
    exact piece_count (Nat.ne_of_gt hn) hK hu hnu (by positivity)
  have he (n : ℕ) : radicalPoly ξ K U z n = ∑ i ∈ J, F i n := by
    have hmap (m : ℕ) (hm : m ∈ spectrumSet K U) : Nat.log 2 m ∈ J :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hm).2))
    exact (sum_fiberwise_of_maps_to hmap (fun m => z m n * exponential (radicalPhase ξ m n))).symm
  have hf (i : ℕ) (hi : i ∈ J) :
      (∑ n ∈ wideBand U, ‖F i n‖ ^ 4) ≤
        C * (U : ℝ) ^ (δ / 2) * (U : ℝ) ^ ((8 : ℝ) / 11) * B ^ 4 := by
    let M := (2 : ℝ) ^ i
    have hm : 1 ≤ M := one_le_pow₀ (by norm_num)
    have hm' := zero_lt_one.trans_le hm
    have hmn : (2 : ℕ) ^ i ≤ N :=
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hi))).trans
        (Nat.pow_log_le_self 2 (Nat.ne_of_gt hn))
    have hmx : M ≤ X := (show (2 : ℝ) ^ i ≤ N by exact_mod_cast hmn).trans hnx
    have hp (n : ℕ) : F i n = radicalWave ξ M (padded (S i) z) n :=
      padded_wave (fiber_indices (K := K) (U := U) (i := i)) ξ z n
    simp_rw [hp]
    have hb := padded_coeff hu' hm' hB hz (show S i ⊆ spectrumSet K U from filter_subset _ _)
    refine (hfourth U M _ _ hU hm hmx (by positivity) hb).trans_eq ?_
    rw [mul_assoc _ ((U : ℝ) * M), quartic_cancel (mul_pos hu' hm')]
  simp_rw [he]
  refine (aggregate_fourth J (wideBand U) F hf).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 4)
    (by positivity)).trans ?_
  calc
    _ = A ^ 4 * C * (U : ℝ) ^ δ * (U : ℝ) ^ ((8 : ℝ) / 11) * B ^ 4 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hu'.le,
        show δ / 8 * (↑(4 : ℕ) : ℝ) = δ / 2 by push_cast; ring]
      have hsplit : (U : ℝ) ^ δ = ((U : ℝ) ^ (δ / 2)) ^ 2 := by
        rw [← Real.rpow_mul_natCast hu'.le]
        congr 1
        push_cast
        ring
      rw [hsplit]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
        (by positivity)

end Chan.Cubic
