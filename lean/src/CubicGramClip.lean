import CubicGram

/-!
# From a local Gram bound to a clipped sixth moment

Use the excess above t as the weight on each interval of width t⁴.
The resulting second moment of the excess bounds both parts of the
clipped cost, using only logarithmically many choices of t.
-/

noncomputable section
open Finset
namespace Chan.Cubic.Gram

variable {U : ℕ} {R L K t : ℝ} {F : ℕ → ℝ}

private lemma window_tail (h : Window U L K F) (hK : 0 < K) (ht : 1 ≤ t)
    {J : Finset ℕ} (hJ : J ⊆ band U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ t ^ 4) :
    (∑ i ∈ J, max (F i / K - t) 0 ^ 2) ≤ L ^ 2 := by
  let w (i : ℕ) := max (F i / K - t) 0
  let Q := ∑ i ∈ J, w i ^ 2
  have hw (i : ℕ) : 0 ≤ w i := le_max_right _ _
  have he (i : ℕ) : F i / K * w i = w i ^ 2 + t * w i := by
    unfold w
    rcases le_total 0 (F i / K - t) with hi | hi
    · rw [max_eq_left hi]
      ring
    · rw [max_eq_right hi]
      ring
  have hq : Q + t * (∑ i ∈ J, w i) ≤ L * Real.sqrt Q + t * ∑ i ∈ J, w i := by
    calc
      _ = ∑ i ∈ J, F i / K * w i := by
        simp_rw [Q, he, sum_add_distrib, ← mul_sum]
      _ = (∑ i ∈ J, F i * w i) / K := by
        simp_rw [div_mul_eq_mul_div, sum_div]
      _ ≤ _ := by
        rw [div_le_iff₀ hK, mul_comm _ K]
        exact h t ht J hJ hd w (fun i _ => hw i)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  change Q ≤ L ^ 2
  nlinarith only [hq, Real.sq_sqrt hQ, sq_nonneg (Real.sqrt Q - L)]

private lemma bin_gap {d : ℝ} (hd : 0 < d) {i j : ℕ}
    (he : ⌊(i : ℝ) / d⌋₊ = ⌊(j : ℝ) / d⌋₊) : (i : ℝ) - j ≤ d := by
  have hi := Nat.lt_floor_add_one ((i : ℝ) / d)
  rw [he, div_lt_iff₀ hd] at hi
  have hj := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity : 0 ≤ (j : ℝ) / d))
  linarith

/-- The normalized excess estimate (15), including the two endpoint bins. -/
theorem tail (h : Window U L K F) (hK : 0 < K) (hUR : (U : ℝ) ≤ R)
    (ht : 1 ≤ t) (htR : t ^ 4 ≤ R) :
    (∑ i ∈ band U, max (F i / K - t) 0 ^ 2) ≤ 3 * R * L ^ 2 / t ^ 4 := by
  have ht4 : 0 < t ^ 4 := pow_pos (zero_lt_one.trans_le ht) _
  have hR := ht4.trans_le htR
  let index (n : ℕ) := ⌊(n : ℝ) / t ^ 4⌋₊
  let B := range (⌊2 * R / t ^ 4⌋₊ + 1)
  have hmap (n : ℕ) (hn : n ∈ band U) : index n ∈ B := by
    have hn' : (n : ℝ) ≤ 2 * U := by exact_mod_cast (mem_Ico.mp hn).2.le
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith : (n : ℝ) ≤ 2 * R) ht4.le)))
  have hcount : (B.card : ℝ) ≤ 3 * R / t ^ 4 := by
    unfold B
    rw [card_range, Nat.cast_add, Nat.cast_one]
    refine (add_le_add (Nat.floor_le (by positivity)) le_rfl).trans ?_
    rw [div_add_one ht4.ne', div_le_div_iff_of_pos_right ht4]
    linarith
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _k ∈ B, L ^ 2 := by
      refine sum_le_sum fun k _ => window_tail h hK ht (filter_subset _ _) ?_
      intro i hi j hj
      have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      rw [abs_sub_le_iff]
      exact ⟨bin_gap ht4 he, bin_gap ht4 he.symm⟩
    _ = (B.card : ℝ) * L ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcount (sq_nonneg _)).trans_eq (by ring)

private def thresholds (R : ℝ) : Finset ℕ :=
  (range (⌊Real.log R / Real.log 16⌋₊ + 1)).filter fun j : ℕ => ((2 : ℝ) ^ j) ^ 4 ≤ R

private lemma threshold_mem {j : ℕ} (hj : ((2 : ℝ) ^ j) ^ 4 ≤ R) :
    j ∈ thresholds R := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), hj⟩
  have hp : (16 : ℝ) ^ j ≤ R := by
    rw [← pow_mul, Nat.mul_comm, pow_mul] at hj
    norm_num at hj
    exact hj
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  exact Nat.le_floor ((le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 16))).mpr hl)

private lemma threshold_count (hR : 1 ≤ R) :
    ((thresholds R).card : ℝ) ≤ 1 + Real.log R / Real.log 16 := by
  have hlog := Real.log_nonneg hR
  have h16 := Real.log_pos (by norm_num : (1 : ℝ) < 16)
  unfold thresholds
  refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
  rw [card_range, Nat.cast_add, Nat.cast_one, add_comm]
  exact add_le_add le_rfl (Nat.floor_le (by positivity))

private lemma clip_layer (hR : 1 ≤ R) {x : ℝ} (hx : 0 ≤ x) :
    clipCost R x ≤ 64 + 1024 * ∑ j ∈ thresholds R,
      ((2 : ℝ) ^ j) ^ 4 * max (x - 2 ^ j) 0 ^ 2 := by
  rcases le_or_gt x 2 with h | h
  · refine (min_le_right _ _).trans ((pow_le_pow_left₀ hx h 6).trans ?_)
    norm_num
    positivity
  let q := min R ((x / 2) ^ 4)
  have hq : 1 ≤ q := le_min hR (one_le_pow₀ (by linarith : 1 ≤ x / 2))
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hq (by norm_num : (1 : ℝ) < 16)
  let t := (2 : ℝ) ^ j
  have ht : (16 : ℝ) ^ j = t ^ 4 := by
    unfold t
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [ht] at hj
  rw [pow_succ, ht] at hj'
  have hmem := threshold_mem (hj.trans (min_le_left _ _))
  have htx : t ≤ x / 2 := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0)
    (by positivity) (hj.trans (min_le_right _ _))
  have hweight : x ≤ 2 * max (x - t) 0 := by linarith [le_max_left (x - t) 0]
  have hcost : clipCost R x ≤ 16 * q * x ^ 2 := by
    unfold q
    rcases le_total R ((x / 2) ^ 4) with hr | hr
    · rw [min_eq_left hr]
      exact (min_le_left _ _).trans
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    · rw [min_eq_right hr]
      exact (min_le_right _ _).trans_eq (by ring)
  calc
    _ ≤ 16 * (t ^ 4 * 16) * (2 * max (x - t) 0) ^ 2 := by
      refine hcost.trans (mul_le_mul (mul_le_mul_of_nonneg_left hj'.le (by norm_num))
        (pow_le_pow_left₀ hx hweight 2) (sq_nonneg _) (by positivity))
    _ = 1024 * (t ^ 4 * max (x - t) 0 ^ 2) := by ring
    _ ≤ _ := by
      refine le_add_of_nonneg_of_le (by norm_num) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact single_le_sum (f := fun k : ℕ => ((2 : ℝ) ^ k) ^ 4 * max (x - 2 ^ k) 0 ^ 2)
        (fun _ _ => by positivity) hmem

private lemma clip_rescale (hK : 1 ≤ K) (hR : 1 ≤ R) (x : ℝ) :
    clipCost R x ≤ K ^ 6 * clipCost R (x / K) := by
  have hp := zero_lt_one.trans_le hK
  have he : x = K * (x / K) := (mul_div_cancel₀ x hp.ne').symm
  unfold clipCost
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · apply (min_le_left _ _).trans
    calc
      _ = K ^ 2 * (R * (x / K) ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by decide : 2 ≤ 6))
        (mul_nonneg (zero_le_one.trans hR) (sq_nonneg _))
  · exact (min_le_right _ _).trans_eq (by rw [← mul_pow, ← he])

/-- Summing the excess bounds gives a single estimate for both pieces of the cost. -/
theorem clipped (h : Window U L K F) (hK : 1 ≤ K) (hUR : (U : ℝ) ≤ R) (hR : 1 ≤ R)
    (hL : 1 ≤ L) (hf : ∀ n, 0 ≤ F n) :
    (∑ i ∈ band U, clipCost R (F i)) ≤
      K ^ 6 * ((64 + 3072 * (1 + Real.log R / Real.log 16)) * R * L ^ 2) := by
  have hK' := zero_lt_one.trans_le hK
  have hR' := zero_lt_one.trans_le hR
  let term (j i : ℕ) := ((2 : ℝ) ^ j) ^ 4 * max (F i / K - 2 ^ j) 0 ^ 2
  have hterm (j : ℕ) (hj : j ∈ thresholds R) :
      (∑ i ∈ band U, term j i) ≤ 3 * R * L ^ 2 := by
    unfold term
    rw [← mul_sum, mul_comm]
    exact (le_div_iff₀ (by positivity)).mp
      (tail h hK' hUR (one_le_pow₀ (by norm_num)) (mem_filter.mp hj).2)
  have hband : ((band U).card : ℝ) ≤ R := by
    simpa only [band, Nat.card_Ico, two_mul, Nat.add_sub_cancel] using hUR
  have hbase : (∑ _i ∈ band U, (64 : ℝ)) ≤ 64 * R * L ^ 2 := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left hband (by norm_num : (0 : ℝ) ≤ 64)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  calc
    _ ≤ ∑ i ∈ band U, K ^ 6 * (64 + 1024 * ∑ j ∈ thresholds R, term j i) := by
      refine sum_le_sum fun i _ => (clip_rescale hK hR _).trans ?_
      exact mul_le_mul_of_nonneg_left (clip_layer hR (div_nonneg (hf i) hK'.le)) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsum := sum_le_sum hterm
      rw [sum_const, nsmul_eq_mul] at hsum
      have hb := hsum.trans (mul_le_mul_of_nonneg_right (threshold_count hR) (by positivity))
      refine (add_le_add hbase (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1024))).trans_eq ?_
      ring

/-- A local loss of R^ε costs at most R^(7ε) after clipping and summing the layers. -/
theorem clipped_rpow {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε)
    (h : Window U L (A * R ^ ε) F) (hUR : (U : ℝ) ≤ R) (hR : 1 ≤ R)
    (hL : 1 ≤ L) (hf : ∀ n, 0 ≤ F n) :
    (∑ i ∈ band U, clipCost R (F i)) ≤
      A ^ 6 * (64 + 3072 * (1 + 1 / ε / Real.log 16)) * R ^ (ε * 7) * R * L ^ 2 := by
  have hp := zero_lt_one.trans_le hR
  have h16 := Real.log_pos (by norm_num : (1 : ℝ) < 16)
  have hpow := Real.one_le_rpow hR hε.le
  have hK := one_le_mul_of_one_le_of_one_le hA hpow
  have hlog : Real.log R / Real.log 16 ≤ (1 / ε / Real.log 16) * R ^ ε := by
    refine (div_le_div_of_nonneg_right (Real.log_le_rpow_div hp.le hε) h16.le).trans_eq ?_
    ring
  have hcost : 64 + 3072 * (1 + Real.log R / Real.log 16) ≤
      (64 + 3072 * (1 + 1 / ε / Real.log 16)) * R ^ ε := by
    linarith only [hpow, hlog]
  have he : R ^ (ε * 7) = (R ^ ε) ^ 7 := by
    simpa using Real.rpow_mul_natCast hp.le ε 7
  refine (clipped h hK hUR hR hL hf).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcost hp.le) (sq_nonneg L))
    (by positivity : 0 ≤ (A * R ^ ε) ^ 6)).trans_eq ?_
  ring

end Chan.Cubic.Gram
