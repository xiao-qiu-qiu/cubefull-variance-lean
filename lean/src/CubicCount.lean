import CubicDefs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Cube-full integers in cube-root coordinates

A prime exponent of residue one or two modulo three contributes to the
fourth or fifth power, respectively. The disjoint prime supports recover
both bases from a cube-full integer or from a positive Fourier frequency.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
open Finset
namespace Chan.Cubic

lemma mem_bases {i : Base} {N M : ℕ} :
    i ∈ bases N M ↔ 1 ≤ i.1 ∧ i.1 ≤ N ∧ 1 ≤ i.2 ∧ i.2 ≤ M ∧ good i.1 i.2 := by
  simp only [bases, mem_filter, mem_product, mem_Icc, and_assoc]

lemma mem_box {i : Base} {B D : ℝ} :
    i ∈ box B D ↔ B < (i.1 : ℝ) ∧ (i.1 : ℝ) ≤ 2 * B ∧
      D < (i.2 : ℝ) ∧ (i.2 : ℝ) ≤ 2 * D ∧ good i.1 i.2 := by
  rw [box, mem_filter, mem_product, mem_Ioc, mem_Ioc]
  by_cases hi : good i.1 i.2
  · simp only [Nat.floor_lt' hi.1.ne_zero, Nat.le_floor_iff' hi.1.ne_zero,
      Nat.floor_lt' hi.2.1.ne_zero, Nat.le_floor_iff' hi.2.1.ne_zero, and_assoc]
  · simp [hi]

lemma period_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < period x y :=
  mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)

lemma period_mono {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxu : x ≤ u) (hyv : y ≤ v) :
    period x y ≤ period u v := by
  unfold period
  exact mul_le_mul (Real.rpow_le_rpow hx hxu (by norm_num))
    (Real.rpow_le_rpow hy hyv (by norm_num)) (Real.rpow_nonneg hy _)
    (Real.rpow_nonneg (hx.trans hxu) _)

lemma period_cube {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (period x y)^3 = x^4 * y^5 := by
  rw [period, mul_pow, ← Real.rpow_mul_natCast hx, ← Real.rpow_mul_natCast hy]
  norm_num

lemma base_cube (i : Base) : (base i)^3 = (i.1 : ℝ)^4 * (i.2 : ℝ)^5 :=
  period_cube (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma base_one {i : Base} (hi : good i.1 i.2) : 1 ≤ base i := by
  have hb : (1 : ℝ) ≤ i.1 := Nat.one_le_cast_iff_ne_zero.mpr hi.1.ne_zero
  have hc : (1 : ℝ) ≤ i.2 := Nat.one_le_cast_iff_ne_zero.mpr hi.2.1.ne_zero
  simpa only [base, period, Real.one_rpow, one_mul] using
    period_mono zero_le_one zero_le_one hb hc

lemma base_pos {i : Base} (hi : good i.1 i.2) : 0 < base i :=
  zero_lt_one.trans_le (base_one hi)

theorem full_iff (n : ℕ) : full n ↔ ∀ p : ℕ, Nat.Prime p → p ∣ n → p^3 ∣ n := by
  by_cases hn : n = 0
  · simp [hn, full]
  constructor
  · intro h p hp hd
    exact (hp.pow_dvd_iff_le_factorization hn).mpr (h p (hp.mem_primeFactors hd hn))
  · intro h p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact (hp'.pow_dvd_iff_le_factorization hn).mp (h p hp' hd)

lemma good_iff_squarefree_mul {b c : ℕ} : good b c ↔ Squarefree (b * c) := by
  rw [good, Nat.squarefree_mul_iff]
  exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩

private lemma valuation {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (p : ℕ) :
    (a^3 * b^4 * c^5).factorization p =
      3 * a.factorization p + 4 * b.factorization p + 5 * c.factorization p := by
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

theorem full_product {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    full (a^3 * b^4 * c^5) := by
  intro p hp
  have h : (a^3 * b^4 * c^5).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [valuation ha hb hc] at h ⊢
  have : 0 < a.factorization p + b.factorization p + c.factorization p := by omega
  omega

private lemma factor_by {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (hf : ∀ k, f k ≤ k) :
    ∃ d : ℕ, 0 < d ∧ ∀ p, d.factorization p = f (n.factorization p) := by
  let v := n.factorization.mapRange f (Nat.eq_zero_of_le_zero (hf 0))
  have hv : v ≤ n.factorization := fun p => hf (n.factorization p)
  refine ⟨v.prod (· ^ ·), Nat.pos_of_dvd_of_pos (Nat.prod_pow_dvd_of_le_factorization hv) hn, ?_⟩
  intro p
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization hv]
  rfl

/-- Assign the two nonzero residues to disjoint squarefree factors. -/
theorem exists_full {n : ℕ} (hn : 0 < n) (hs : full n) :
    ∃ a b c : ℕ, 0 < a ∧ good b c ∧ a^3 * b^4 * c^5 = n := by
  obtain ⟨a, ha, va⟩ := factor_by hn (fun k => k / 3 - if k % 3 = 0 then 0 else 1)
    (fun k => Nat.le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _))
  obtain ⟨b, hb, vb⟩ := factor_by hn (fun k => if k % 3 = 1 then 1 else 0)
    (by intro k; split <;> omega)
  obtain ⟨c, hc, vc⟩ := factor_by hn (fun k => if k % 3 = 2 then 1 else 0)
    (by intro k; split <;> omega)
  refine ⟨a, b, c, ha, good_iff_squarefree_mul.mpr ?_, ?_⟩
  · apply (Nat.squarefree_iff_factorization_le_one (Nat.mul_pos hb hc).ne').mpr
    intro p
    rw [Nat.factorization_mul hb.ne' hc.ne', Finsupp.add_apply, vb, vc]
    split_ifs <;> omega
  · apply Nat.eq_of_factorization_eq (by positivity) hn.ne'
    intro p
    have hk : n.factorization p = 0 ∨ 3 ≤ n.factorization p :=
      or_iff_not_imp_left.mpr fun h => hs p (Finsupp.mem_support_iff.mpr h)
    rw [valuation ha hb hc, va, vb, vc]
    split_ifs <;> omega

private lemma valuation_sum_le_one {b c : ℕ} (h : good b c) (p : ℕ) :
    b.factorization p + c.factorization p ≤ 1 := by
  have hbc := (good_iff_squarefree_mul.mp h).natFactorization_le_one p
  rwa [Nat.factorization_mul h.1.ne_zero h.2.1.ne_zero, Finsupp.add_apply] at hbc

theorem unique_full {a b c d e f : ℕ} (ha : 0 < a) (hbc : good b c)
    (hd : 0 < d) (hef : good e f) (he : a^3 * b^4 * c^5 = d^3 * e^4 * f^5) :
    a = d ∧ b = e ∧ c = f := by
  have aux (p : ℕ) : a.factorization p = d.factorization p ∧
      b.factorization p = e.factorization p ∧ c.factorization p = f.factorization p := by
    have h := congrArg (fun x : ℕ => x.factorization p) he
    rw [valuation ha (Nat.pos_of_ne_zero hbc.1.ne_zero) (Nat.pos_of_ne_zero hbc.2.1.ne_zero),
      valuation hd (Nat.pos_of_ne_zero hef.1.ne_zero) (Nat.pos_of_ne_zero hef.2.1.ne_zero)] at h
    have h₁ := valuation_sum_le_one hbc p
    have h₂ := valuation_sum_le_one hef p
    have hq : a.factorization p + b.factorization p + c.factorization p =
        d.factorization p + e.factorization p + f.factorization p := by omega
    omega
  exact ⟨Nat.eq_of_factorization_eq ha.ne' hd.ne' (fun p => (aux p).1),
    Nat.eq_of_factorization_eq hbc.1.ne_zero hef.1.ne_zero (fun p => (aux p).2.1),
    Nat.eq_of_factorization_eq hbc.2.1.ne_zero hef.2.1.ne_zero (fun p => (aux p).2.2)⟩

/-- Cubing the cross product identifies the integer multiplier and both bases. -/
theorem freq_inj {i j : Base} {m n : ℕ} (hi : good i.1 i.2) (hj : good j.1 j.2)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (he : (m : ℝ) / base i = (n : ℝ) / base j) :
    i = j ∧ m = n := by
  have heq := (div_eq_div_iff (base_pos hi).ne' (base_pos hj).ne').mp he
  have hc := congrArg (fun x : ℝ => x^3) heq
  rw [mul_pow, mul_pow, base_cube, base_cube, ← mul_assoc, ← mul_assoc] at hc
  obtain ⟨hmn, hb, hc'⟩ := unique_full hm hj hn hi (by exact_mod_cast hc)
  exact ⟨Prod.ext hb.symm hc'.symm, hmn⟩

lemma product_le_cube {i : Base} {a : ℕ} {t : ℝ} (hi : good i.1 i.2) (ht : 0 ≤ t) :
    a^3 * i.1^4 * i.2^5 ≤ ⌊t^3⌋₊ ↔ a ≤ ⌊t / base i⌋₊ := by
  have hp := base_pos hi
  rw [Nat.le_floor_iff (pow_nonneg ht _), Nat.le_floor_iff (div_nonneg ht hp.le),
    le_div_iff₀ hp]
  push_cast
  rw [mul_assoc, ← base_cube i, ← mul_pow]
  exact pow_le_pow_iff_left₀ (mul_nonneg (Nat.cast_nonneg a) hp.le) ht (by decide)

/-- The two independent cutoffs contain every base contributing a positive row. -/
lemma mem_bases_of_base_le {i : Base} {t : ℝ} {N M : ℕ} (hi : good i.1 i.2)
    (hit : base i ≤ t) (hb : t ≤ (N : ℝ)^((4 : ℝ)/3)) (hc : t ≤ (M : ℝ)^((5 : ℝ)/3)) :
    i ∈ bases N M := by
  have hb₁ : (1 : ℝ) ≤ i.1 := Nat.one_le_cast_iff_ne_zero.mpr hi.1.ne_zero
  have hc₁ : (1 : ℝ) ≤ i.2 := Nat.one_le_cast_iff_ne_zero.mpr hi.2.1.ne_zero
  refine mem_bases.mpr ⟨Nat.one_le_cast.mp hb₁, ?_, Nat.one_le_cast.mp hc₁, ?_, hi⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    apply (Real.rpow_le_rpow_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by norm_num : (0 : ℝ) < 4 / 3)).mp
    apply le_trans _ (hit.trans hb)
    simpa only [base, period, Real.one_rpow, mul_one] using
      period_mono (Nat.cast_nonneg i.1) zero_le_one le_rfl hc₁
  · apply (Nat.cast_le (α := ℝ)).mp
    apply (Real.rpow_le_rpow_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by norm_num : (0 : ℝ) < 5 / 3)).mp
    apply le_trans _ (hit.trans hc)
    simpa only [base, period, Real.one_rpow, one_mul] using
      period_mono zero_le_one (Nat.cast_nonneg i.2) hb₁ le_rfl

/-- Count the positive multipliers in each row, including the top endpoint. -/
theorem count_formula {t : ℝ} {N M : ℕ} (ht : 0 ≤ t)
    (hb : t ≤ (N : ℝ)^((4 : ℝ)/3)) (hc : t ≤ (M : ℝ)^((5 : ℝ)/3)) :
    count (t^3) = ∑ i ∈ bases N M, (⌊t / base i⌋ : ℝ) := by
  let row (i : Base) := Icc 1 ⌊t / base i⌋₊
  have key : ((bases N M).sigma row).card = ((Icc 1 ⌊t^3⌋₊).filter full).card := by
    apply card_bij (fun ia _ => ia.2^3 * ia.1.1^4 * ia.1.2^5)
    · rintro ⟨i, a⟩ h
      obtain ⟨hi, ha⟩ := mem_sigma.mp h
      obtain ⟨hb₁, _, hc₁, _, hg⟩ := mem_bases.mp hi
      obtain ⟨ha₁, hle⟩ := mem_Icc.mp ha
      have hp : 0 < a^3 * i.1^4 * i.2^5 := by positivity
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, (product_le_cube hg ht).mpr hle⟩,
        full_product ha₁ hb₁ hc₁⟩
    · rintro ⟨i, a⟩ h ⟨j, d⟩ h' he
      obtain ⟨hi, ha⟩ := mem_sigma.mp h
      obtain ⟨hj, hd⟩ := mem_sigma.mp h'
      obtain ⟨rfl, h₁, h₂⟩ := unique_full (mem_Icc.mp ha).1 (mem_bases.mp hi).2.2.2.2
        (mem_Icc.mp hd).1 (mem_bases.mp hj).2.2.2.2 he
      have hij : i = j := Prod.ext h₁ h₂
      subst j
      rfl
    · intro n hn
      obtain ⟨h, hs⟩ := mem_filter.mp hn
      obtain ⟨a, b, c, ha, hg, rfl⟩ := exists_full (mem_Icc.mp h).1 hs
      have hle := (product_le_cube (i := (b, c)) hg ht).mp (mem_Icc.mp h).2
      have hit := (one_le_div (base_pos (i := (b, c)) hg)).mp
        ((Nat.one_le_floor_iff _).mp (ha.trans_le hle))
      exact ⟨⟨(b, c), a⟩, mem_sigma.mpr ⟨mem_bases_of_base_le hg hit hb hc,
        mem_Icc.mpr ⟨ha, hle⟩⟩, rfl⟩
  rw [count, ← key, card_sigma, Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have hp := base_pos (mem_bases.mp hi).2.2.2.2
  simp [row, Nat.card_Icc, natCast_floor_eq_intCast_floor (div_nonneg ht hp.le)]

/-- The two reciprocal powers give an absolutely summable majorant. -/
theorem summable_rate :
    Summable fun i : Base => if good i.1 i.2 then 1 / base i else 0 := by
  have hb := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 4 / 3)
  have hc := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 5 / 3)
  refine Summable.of_nonneg_of_le ?_ ?_
    (hb.mul_of_nonneg hc (fun _ => by positivity) (fun _ => by positivity))
  · intro i
    unfold base period
    split <;> positivity
  · intro i
    rw [div_mul_div_comm, one_mul]
    unfold base period
    split
    · exact le_rfl
    · positivity

/-- For fixed height the floor sum has finite support, even at height zero. -/
theorem count_hasSum {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun i : Base => if good i.1 i.2 then (⌊t / base i⌋ : ℝ) else 0)
      (count (t^3)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 t)
  obtain ⟨h₁, htN⟩ := max_le_iff.mp hN
  have hb : t ≤ (N : ℝ)^((4 : ℝ)/3) :=
    htN.trans (Real.self_le_rpow_of_one_le h₁ (by norm_num))
  have hc : t ≤ (N : ℝ)^((5 : ℝ)/3) :=
    htN.trans (Real.self_le_rpow_of_one_le h₁ (by norm_num))
  have he : count (t^3) =
      ∑ i ∈ bases N N, if good i.1 i.2 then (⌊t / base i⌋ : ℝ) else 0 := by
    rw [count_formula ht hb hc]
    exact sum_congr rfl fun i hi => (ite_eq_left (mem_bases.mp hi).2.2.2.2).symm
  rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  split
  · rename_i hg
    have hlt : t < base i := lt_of_not_ge fun hit => hi (mem_bases_of_base_le hg hit hb hc)
    rw [Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg ht (base_pos hg).le, (div_lt_one (base_pos hg)).mpr hlt⟩, Int.cast_zero]
  · rfl

/-- Exact centering for every real nonnegative increment. -/
theorem count_diff {t H : ℝ} (ht : 0 ≤ t) (hH : 0 ≤ H) :
    HasSum (fun i : Base => if good i.1 i.2 then diff H (base i) t else 0)
      (count ((t+H)^3) - count (t^3) - K₃*H) := by
  have hK : HasSum (fun i : Base => if good i.1 i.2 then 1 / base i else 0) K₃ :=
    summable_rate.hasSum
  refine (((count_hasSum (add_nonneg ht hH)).sub (count_hasSum ht)).sub
    (hK.mul_right H)).congr_fun ?_
  intro i
  by_cases hi : good i.1 i.2
  · simp only [ite_eq_left hi, diff, saw, add_div]
    ring
  · simp [hi]

end Chan.Cubic
