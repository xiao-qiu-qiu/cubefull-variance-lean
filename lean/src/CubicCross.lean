import CubicCrossScale
import ChanSpacingSum

/-!
# The weighted cross-frequency estimate

The reciprocal kernel is summed over a finite set of strictly positive gaps.
Two applications of summation by parts then insert the harmonic weights.
All bounds hold for arbitrary subsets of either small-base region.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
open Finset
namespace Chan.Cubic
namespace Cross

variable {T H r w : ℝ} {S : Finset Base}

private lemma good_of_mem (hs : Covered (maxBase T H) r w S)
    {i : Base} (hi : i ∈ S) : good i.1 i.2 := by
  rcases hs with h | ⟨_, _, h, _⟩
  · exact (h.mem i hi).1
  · exact (h.mem i hi).1

private lemma gap_bound (s : Scale T H r w) (hs : Covered (maxBase T H) r w S)
    {X Y : ℝ} (hX : X ≤ r^9600) (hY : Y ≤ r^9600)
    (p : Point) (hp : p ∈ off S X Y) : T * gap p ≤ r^12000 := by
  obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨_, hm, _, hn⟩ := mem_ratios.mp ha
  obtain ⟨hi, hj⟩ := mem_product.mp hb
  have gi := good_of_mem hs hi
  have gj := good_of_mem hs hj
  have hx := (div_le_self (Nat.cast_nonneg _) (base_one gi)).trans (hm.trans hX)
  have hy := (div_le_self (Nat.cast_nonneg _) (base_one gj)).trans (hn.trans hY)
  have hx₀ := div_nonneg (Nat.cast_nonneg p.1.1) (base_pos gi).le
  have hy₀ := div_nonneg (Nat.cast_nonneg p.1.2) (base_pos gj).le
  have hd : gap p ≤ r^9600 :=
    abs_le.mpr ⟨by linarith only [hy, hx₀], by linarith only [hx, hy₀]⟩
  exact (mul_le_mul s.time_le hd (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The cutoff covers the full support of the reciprocal kernel. -/
private lemma cutoff (hr : 1 ≤ r) :
    ∃ k : ℕ, r^12000 ≤ (2 : ℝ)^k ∧ 2 + 2 * (k : ℝ) ≤ 50000 * r := by
  refine ⟨⌈r⌉₊ * 12000, ?_, ?_⟩
  · have h : r ≤ (2 : ℝ)^⌈r⌉₊ := by
      refine (Nat.le_ceil r).trans ?_
      exact_mod_cast (Nat.lt_two_pow_self (n := ⌈r⌉₊)).le
    rw [pow_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans hr) h _
  · push_cast
    linarith only [hr, Nat.ceil_lt_add_one (zero_le_one.trans hr)]

private lemma kernel_bound (A : Finset Point) (z : Point → ℝ) {L : ℝ}
    (hr : 1 ≤ r) (hL : 0 ≤ L) (hz : ∀ p ∈ A, z p ≤ r^12000)
    (hc : ∀ u : ℝ, 1 ≤ u → ((A.filter fun p => z p ≤ u).card : ℝ) ≤ L * u) :
    ∑ p ∈ A, min 1 (1 / z p) ≤ L * (50000 * r) := by
  obtain ⟨k, hk, hsize⟩ := cutoff hr
  have hall : A.filter (fun p => z p ≤ 2^k) = A :=
    filter_true_of_mem fun p hp => (hz p hp).trans hk
  have h := hc (2^k) (one_le_pow₀ (by norm_num))
  rw [hall] at h
  have htail : (A.card : ℝ) / 2^k ≤ L := (div_le_iff₀ (by positivity)).mpr h
  refine (Spacing.weightedBound A z hc k).trans ?_
  linarith only [htail, mul_le_mul_of_nonneg_left hsize hL]

private lemma drop_zero (T : ℝ) (p : Point) :
    (if 0 < gap p then min 1 (1 / (T * gap p)) else 0) =
    oscWeight T p.1.1 p.1.2 p.2.1 p.2.2 := by
  change _ = min 1 (1 / (T * gap p))
  split
  · rfl
  · rename_i hn
    have he : gap p = 0 := le_antisymm (le_of_not_gt hn) (abs_nonneg _)
    simp [he]

private lemma off_sum (T : ℝ) (m n : ℕ) (S : Finset Base) :
    (∑ p ∈ off S m n, min 1 (1 / (T * gap p))) =
      ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 n, ∑ i ∈ S, ∑ j ∈ S, oscWeight T a b i j := by
  rw [off, sum_filter]
  simp only [drop_zero, ratios, Nat.floor_natCast, sum_product]

/-- Rectangular harmonic prefixes, before inserting the two reciprocal weights. -/
theorem prefix_bound (s : Scale T H r w) (hs : Covered (maxBase T H) r w S)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hm' : m ≤ ⌊r^9600⌋₊) (hn' : n ≤ ⌊r^9600⌋₊) :
    (∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 n, ∑ i ∈ S, ∑ j ∈ S, oscWeight T a b i j) ≤
      (300000 * 50000 * w * r^2) * m * n := by
  have hr := s.r_one
  have hw := s.w_pos
  have hx := (Nat.le_floor_iff (show 0 ≤ r^9600 by positivity)).mp hm'
  have hy := (Nat.le_floor_iff (show 0 ≤ r^9600 by positivity)).mp hn'
  rw [← off_sum]
  refine (kernel_bound (off S m n) (fun p => T * gap p)
    (L := 300000 * w * r * ((m : ℝ) * n)) hr (by positivity)
    (gap_bound s hs hx hy) ?_).trans_eq (by ring)
  intro u hu
  simpa only [near, le_div_iff₀' s.time_pos] using
    near_bound s hs (Nat.one_le_cast.mpr hm) (Nat.one_le_cast.mpr hn) hx hu

/-- Domination of all prefix sums is preserved by positive decreasing weights
1 / n. Subtract the constant majorant before summation by parts. -/
private lemma harmonic_compare {N : ℕ} {f : ℕ → ℝ} {D : ℝ}
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ N → ∑ i ∈ Icc 1 m, f i ≤ D * m) :
    (∑ i ∈ Icc 1 N, 1 / (i : ℝ) * f i) ≤ (∑ i ∈ Icc 1 N, 1 / (i : ℝ)) * D := by
  let d (i : ℕ) := f i - D
  have hsum (m : ℕ) (hm : m ≤ N) : ∑ i ∈ Icc 1 m, d i ≤ 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm₀
    · simp
    simp only [d, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
      Nat.add_sub_cancel, sub_nonpos, mul_comm (m : ℝ) D]
    exact h m hm₀ hm
  have aux (m : ℕ) (hm : m ≤ N) :
      ∑ i ∈ Icc 1 m, 1 / (i : ℝ) * d i ≤ 1 / (m : ℝ) * ∑ i ∈ Icc 1 m, d i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos m), sum_Icc_succ_top (Nat.succ_pos m), mul_add]
      have hm' := Nat.le_of_succ_le hm
      refine add_le_add ((ih hm').trans ?_) le_rfl
      rcases Nat.eq_zero_or_pos m with rfl | hm₀
      · simp
      exact mul_le_mul_of_nonpos_right
        (one_div_le_one_div_of_le (Nat.cast_pos.mpr hm₀) (Nat.cast_le.mpr m.le_succ)) (hsum m hm')
  have hend := (aux N le_rfl).trans (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (hsum N le_rfl))
  simpa only [d, mul_sub, sum_sub_distrib, ← sum_mul, sub_nonpos] using hend

/-- Two-dimensional Abel summation on arbitrary rectangular prefixes. -/
theorem harmonic_rectangle {N : ℕ} {f : ℕ → ℕ → ℝ} {L : ℝ}
    (h : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≤ N → n ≤ N →
      (∑ i ∈ Icc 1 m, ∑ j ∈ Icc 1 n, f i j) ≤ L * m * n) :
    (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, 1 / (i : ℝ) * (1 / (j : ℝ)) * f i j) ≤
      (∑ i ∈ Icc 1 N, 1 / (i : ℝ))^2 * L := by
  let g (i : ℕ) := ∑ j ∈ Icc 1 N, 1 / (j : ℝ) * f i j
  let A := ∑ i ∈ Icc 1 N, 1 / (i : ℝ)
  have hg (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ N) : ∑ i ∈ Icc 1 m, g i ≤ A * L * m := by
    unfold g
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [mul_assoc]
    refine harmonic_compare (fun n hn hn' => ?_)
    rw [sum_comm]
    exact h m n hm hn hm' hn'
  calc
    _ = ∑ i ∈ Icc 1 N, 1 / (i : ℝ) * g i := by simp only [g, mul_sum, mul_assoc]
    _ ≤ A * (A * L) := harmonic_compare hg
    _ = _ := by rw [← mul_assoc, ← sq]

private lemma harmonic_bound (hr : 1 ≤ r) :
    ∑ i ∈ Icc 1 ⌊r^9600⌋₊, 1 / (i : ℝ) ≤ 11000 * r := by
  have hpow := one_le_pow₀ hr (n := 9600)
  have hl := log_width hr hpow (le_mul_of_one_le_left (by positivity) (by norm_num))
  refine le_trans ?_ (show 1 + Real.log (r^9600) ≤ 11000 * r by linarith only [hr, hl])
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
    harmonic_floor_le_one_add_log (r^9600) hpow

theorem weighted_bound (s : Scale T H r w) (hs : Covered (maxBase T H) r w S) :
    crossWeight T ⌊r^9600⌋₊ S ≤ (300000 * 50000 * 11000^2) * (w * r^6) := by
  have hr := s.r_one
  have hw := s.w_pos
  have h := harmonic_rectangle (N := ⌊r^9600⌋₊)
    (f := fun m n => ∑ i ∈ S, ∑ j ∈ S, oscWeight T m n i j)
    (L := 300000 * 50000 * w * r^2)
    (fun _ _ hm hn hm' hn' => prefix_bound s hs hm hn hm' hn')
  refine h.trans ?_
  calc
    _ ≤ (11000 * r)^2 * (300000 * 50000 * w * r^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (harmonic_bound hr) 2
    _ = (300000 * 50000 * 11000^2) * (w * r^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) hw.le) (by positivity)

end Cross

/-- Uniform off-diagonal bound for both small-base regions. -/
theorem cross_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (T H : ℝ) (S : Finset Base),
      Short T H → Dominant T H S ∨ Minor T H S →
      crossWeight T (harmonics T H) S ≤ C * H^((3 : ℝ)/4) / (T/H)^((1 : ℝ)/200) := by
  refine ⟨300000 * 50000 * 11000^2, by positivity, ?_⟩
  intro T H S hs hS
  obtain ⟨r, w, s, hc, hm, he⟩ := Cross.normalize hs hS
  rw [hm, mul_div_assoc, ← he]
  exact Cross.weighted_bound s hc

/-- The exponent used by the small-base Fourier estimate. -/
theorem cross_bound_400 :
    ∃ C : ℝ, 0 < C ∧ ∀ (T H : ℝ) (S : Finset Base),
      Short T H → Dominant T H S ∨ Minor T H S →
      crossWeight T (harmonics T H) S ≤ C * H^((3 : ℝ)/4) / (T/H)^((1 : ℝ)/400) := by
  obtain ⟨C, hC, hc⟩ := cross_bound
  refine ⟨C, hC, ?_⟩
  intro T H S hs hS
  have hH := zero_lt_one.trans_le hs.hh
  have hJ := (one_le_div hH).mpr hs.ht
  have hJ₀ := zero_lt_one.trans_le hJ
  exact (hc T H S hs hS).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)))

end Chan.Cubic
