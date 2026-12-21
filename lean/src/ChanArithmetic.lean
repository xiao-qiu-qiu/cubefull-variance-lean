import ChanDefs

/-!
# Parameterizing squarefull integers

Writing a positive integer as a square times a squarefree number b,
it is squarefull precisely when b divides the square root of the square part.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
namespace Chan

lemma mem_sf {b N : ℕ} : b ∈ sf N ↔ 1 ≤ b ∧ b ≤ N ∧ Squarefree b := by
  simp only [sf, mem_filter, mem_Icc, and_assoc]

lemma valuation {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k p : ℕ) :
    (a^2 * b^k).factorization p = 2 * a.factorization p + k * b.factorization p := by
  rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

theorem unique_square_factor {a b c d : ℕ} (ha : 0 < a) (hb : Squarefree b)
    (hc : 0 < c) (hd : Squarefree d) (h : a^2 * b = c^2 * d) : a = c ∧ b = d := by
  have aux (p : ℕ) :
      a.factorization p = c.factorization p ∧ b.factorization p = d.factorization p := by
    have e := congrArg (fun x : ℕ => x.factorization p) h
    change (a^2 * b).factorization p = (c^2 * d).factorization p at e
    have ab := valuation ha (Nat.pos_of_ne_zero hb.ne_zero) 1 p
    have cd := valuation hc (Nat.pos_of_ne_zero hd.ne_zero) 1 p
    simp only [pow_one, one_mul] at ab cd
    have := (Nat.squarefree_iff_factorization_le_one hb.ne_zero).mp hb p
    have := (Nat.squarefree_iff_factorization_le_one hd.ne_zero).mp hd p
    omega
  exact ⟨Nat.factorization_inj ha.ne' hc.ne' (Finsupp.ext fun p => (aux p).1),
    Nat.factorization_inj hb.ne_zero hd.ne_zero (Finsupp.ext fun p => (aux p).2)⟩

theorem unique_full {a b c d : ℕ} (ha : 0 < a) (hb : Squarefree b)
    (hc : 0 < c) (hd : Squarefree d) (h : a^2 * b^3 = c^2 * d^3) : a = c ∧ b = d := by
  have h1 : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
  have h2 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have he : (a*b)^2 * b = (c*d)^2 * d := by
    simpa only [mul_pow, mul_assoc, ← pow_succ] using
      (show a ^ 2 * b ^ (2+1) = c ^ 2 * d ^ (2+1) from h)
  obtain ⟨hprod,rfl⟩ := unique_square_factor (Nat.mul_pos ha h1) hb (Nat.mul_pos hc h2) hd he
  exact ⟨Nat.eq_of_mul_eq_mul_right h1 hprod,rfl⟩

theorem full_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : squarefull (a^2 * b^3) := by
  intro p hp
  have hn : (a^2 * b^3).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [valuation ha hb] at hn ⊢
  omega

theorem exists_full {n : ℕ} (hn : 0 < n) (hs : squarefull n) :
    ∃ a b : ℕ, 0 < a ∧ Squarefree b ∧ a^2 * b^3 = n := by
  obtain ⟨c,b,rfl,hb⟩ := exists_sq_mul_squarefree n
  have hc : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
  have hb' := Nat.pos_of_ne_zero hb.ne_zero
  have dvd : b ∣ c := by
    rw [← Nat.factorization_le_iff_dvd hb.ne_zero hc.ne']
    intro p
    have hl := (Nat.squarefree_iff_factorization_le_one hb.ne_zero).mp hb p
    have he := valuation hc hb' 1 p
    simp only [pow_one, one_mul] at he
    by_cases h : (c^2 * b).factorization p = 0
    · omega
    have bound := hs p (Finsupp.mem_support_iff.mpr h)
    omega
  obtain ⟨a,rfl⟩ := dvd
  refine ⟨a,b,Nat.pos_of_ne_zero (by intro h; simp [h] at hc),hb,?_⟩
  rw [mul_pow, mul_comm (b^2), mul_assoc, pow_succ b 2]

lemma p32_pos {x : ℝ} (h : 0 < x) : 0 < p32 x := Real.rpow_pos_of_pos h _

lemma p32_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : p32 x ≤ p32 y :=
  Real.rpow_le_rpow hx hxy (by norm_num)

lemma p32_sq {x : ℝ} (hx : 0 ≤ x) : (p32 x)^2 = x^3 := by
  unfold p32
  rw [← Real.rpow_mul_natCast hx]
  norm_num

lemma product_le_sq {a b : ℕ} {t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    a^2 * b^3 ≤ ⌊t^2⌋₊ ↔ a ≤ ⌊t / p32 b⌋₊ := by
  have hd := p32_pos (Nat.cast_pos (α := ℝ) |>.mpr hb)
  rw [Nat.le_floor_iff (sq_nonneg _), Nat.le_floor_iff (div_nonneg ht hd.le), le_div_iff₀ hd]
  push_cast
  rw [← p32_sq (Nat.cast_nonneg b), ← mul_pow]
  exact sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg a) hd.le) ht

theorem count_formula {t : ℝ} {N : ℕ} (ht : 0 ≤ t) (hN : t ≤ p32 N) :
    Q (t^2) = ∑ b ∈ sf N, (⌊t / p32 b⌋₊ : ℝ) := by
  let row (b : ℕ) := Icc 1 ⌊t / p32 b⌋₊
  have key : ((sf N).sigma row).card =
      ((Icc 1 ⌊t^2⌋₊).filter squarefull).card := by
    apply card_bij (fun i _ => i.2^2 * i.1^3)
    · rintro ⟨b,a⟩ hi
      obtain ⟨hb,ha⟩ := mem_sigma.mp hi
      obtain ⟨h1,_,_⟩ := mem_sf.mp hb
      obtain ⟨h2,hle⟩ := mem_Icc.mp ha
      have hp := Nat.mul_pos (Nat.pow_pos h2 (n:=2)) (Nat.pow_pos h1 (n:=3))
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,(product_le_sq h1 ht).mpr hle⟩,full_product h2 h1⟩
    · rintro ⟨b,a⟩ hi ⟨d,c⟩ hj he
      obtain ⟨hb,ha⟩ := mem_sigma.mp hi
      obtain ⟨hd,hc⟩ := mem_sigma.mp hj
      obtain ⟨rfl,rfl⟩ := unique_full (mem_Icc.mp ha).1 (mem_sf.mp hb).2.2
        (mem_Icc.mp hc).1 (mem_sf.mp hd).2.2 he
      rfl
    · intro n hn
      obtain ⟨h,hs⟩ := mem_filter.mp hn
      obtain ⟨a,b,ha,hb,rfl⟩ := exists_full (mem_Icc.mp h).1 hs
      have hb' := Nat.pos_of_ne_zero hb.ne_zero
      have hle := (product_le_sq hb' ht).mp (mem_Icc.mp h).2
      have hbN : b ≤ N := by
        have hp : 0 < p32 b := p32_pos (by exact_mod_cast hb')
        have hu := (le_div_iff₀ hp).mp ((Nat.le_floor_iff (div_nonneg ht hp.le)).mp
          (show 1 ≤ ⌊t / p32 b⌋₊ from ha.trans_le hle))
        rw [Nat.cast_one,one_mul] at hu
        exact_mod_cast (Real.rpow_le_rpow_iff (Nat.cast_nonneg b) (Nat.cast_nonneg N)
          (by norm_num : (0:ℝ) < 3/2)).mp (hu.trans hN)
      exact ⟨⟨b,a⟩,mem_sigma.mpr ⟨mem_sf.mpr ⟨hb',hbN,hb⟩,mem_Icc.mpr ⟨ha,hle⟩⟩,rfl⟩
  rw [Q, ← key, card_sigma, Nat.cast_sum]
  refine sum_congr rfl fun b _ => ?_
  simp [row, Nat.card_Icc]

end Chan
