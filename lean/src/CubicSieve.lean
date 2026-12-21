import CubicDefs
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# The two-variable cube-full sieve

The coefficient at a prime is given by
`(1 + X + Y)(1 - X)(1 - Y) = 1 - X² - XY - Y² + X²Y + XY²`.
We evaluate divisor sums on a common finite set of primes. Taking divisors
of squared factorials exhausts the positive integers and retains every
local monomial, including those on the long continuous tail.
-/

noncomputable section
open Finset Filter
open scoped Topology

namespace Chan.Cubic

private def coeff (i j : ℕ) : ℝ :=
  if i + j = 0 then 1 else if i + j = 2 then -1
  else if i + j = 3 ∧ i ≤ 2 ∧ j ≤ 2 then 1 else 0

/-- The joint divisor coefficients for squarefreeness of the product. -/
def g (h k : ℕ) : ℝ :=
  if h = 0 ∨ k = 0 then 0 else
    ∏ p ∈ h.primeFactors ∪ k.primeFactors, coeff (h.factorization p) (k.factorization p)

@[simp] theorem g_zero_left (k : ℕ) : g 0 k = 0 := by simp [g]

@[simp] theorem g_zero_right (h : ℕ) : g h 0 = 0 := by simp [g]

private lemma outside {n p : ℕ} (hp : p ∉ n.primeFactors) : n.factorization p = 0 :=
  n.factorization.notMem_support_iff.mp hp

private lemma g_prod {h k : ℕ} {s : Finset ℕ} (hh : h ≠ 0) (hk : k ≠ 0)
    (hs : h.primeFactors ⊆ s) (ks : k.primeFactors ⊆ s) :
    g h k = ∏ p ∈ s, coeff (h.factorization p) (k.factorization p) := by
  rw [g, ite_eq_right (not_or.mpr ⟨hh, hk⟩)]
  refine prod_subset (union_subset hs ks) fun p _ hp => ?_
  rw [outside (fun h => hp (mem_union_left _ h)), outside (fun h => hp (mem_union_right _ h))]
  norm_num [coeff]

/-- Sum over valuations on a common set, allowing a non-unit weight at exponent zero. -/
private lemma divisor_prod {n : ℕ} {s : Finset ℕ} (hn : n ≠ 0) (hs : n.primeFactors ⊆ s)
    (w : ℕ → ℕ → ℝ) :
    (∑ d ∈ n.divisors, ∏ p ∈ s, w p (d.factorization p)) =
      ∏ p ∈ s, ∑ i ∈ range (n.factorization p + 1), w p i := by
  rw [prod_sum]
  refine sum_bij (fun d _ p _ => d.factorization p) ?_ ?_ ?_ ?_
  · intro d hd
    have hle := (Nat.factorization_le_iff_dvd (Nat.pos_of_mem_divisors hd).ne' hn).mpr
      (Nat.dvd_of_mem_divisors hd)
    exact mem_pi.mpr fun p _ => mem_range.mpr (Nat.lt_succ_of_le (hle p))
  · intro d hd e he heq
    apply Nat.eq_of_factorization_eq (Nat.pos_of_mem_divisors hd).ne' (Nat.pos_of_mem_divisors he).ne'
    intro p
    by_cases hp : p ∈ s
    · exact congrFun (congrFun heq p) hp
    · have hm {a : ℕ} (ha : a ∈ n.divisors) : p ∉ a.primeFactors :=
        fun h => hp (hs (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors ha) hn h))
      rw [outside (hm hd), outside (hm he)]
  · intro e he
    have hle : Finsupp.indicator s e ≤ n.factorization := by
      intro p
      by_cases hp : p ∈ s
      · rw [Finsupp.indicator_of_mem hp]
        exact Nat.le_of_lt_succ (mem_range.mp (mem_pi.mp he p hp))
      · rw [Finsupp.indicator_of_notMem hp]
        exact Nat.zero_le _
    refine ⟨_, Nat.mem_divisors.mpr ⟨Nat.prod_pow_dvd_of_le_factorization hle, hn⟩, ?_⟩
    funext p hp
    rw [Nat.factorization_prod_pow_eq_self_of_le_factorization hle, Finsupp.indicator_of_mem hp]
  · intro d _
    exact (prod_attach s (fun p => w p (d.factorization p))).symm

private lemma double_prod {b c : ℕ} {s : Finset ℕ} (hb : b ≠ 0) (hc : c ≠ 0)
    (bs : b.primeFactors ⊆ s) (cs : c.primeFactors ⊆ s)
    (f : ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ h k, h ≠ 0 → k ≠ 0 → h.primeFactors ⊆ s → k.primeFactors ⊆ s →
      f h k = ∏ p ∈ s, w p (h.factorization p) (k.factorization p)) :
    (∑ k ∈ c.divisors, ∑ h ∈ b.divisors, f h k) =
      ∏ p ∈ s, ∑ j ∈ range (c.factorization p + 1),
        ∑ i ∈ range (b.factorization p + 1), w p i j := by
  rw [← divisor_prod hc cs (fun p j => ∑ i ∈ range (b.factorization p + 1), w p i j)]
  refine sum_congr rfl fun k hk => ?_
  rw [← divisor_prod hb bs (fun p i => w p i (k.factorization p))]
  refine sum_congr rfl fun h hh => hw h k (Nat.pos_of_mem_divisors hh).ne'
    (Nat.pos_of_mem_divisors hk).ne' ?_ ?_
  · exact (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hh) hb).trans bs
  · exact (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hk) hc).trans cs

private lemma sum_degree_two (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 2 < i → f i = 0) :
    (∑ i ∈ range (n + 1), f i) =
      f 0 + (if 1 ≤ n then f 1 else 0) + (if 2 ≤ n then f 2 else 0) := by
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left (by omega : 1 ≤ n), ite_eq_left hn,
      ← sum_subset (range_mono (by omega : 3 ≤ n + 1))
        (f := f) (fun i _ hi => hf i (by simp only [mem_range] at hi; omega))]
    simp [sum_range_succ]
  · interval_cases n <;> norm_num [sum_range_succ]

/-- Evaluate the six monomials inside a rectangle of prime exponents. -/
private lemma local_sum (a b : ℕ) (w : ℕ → ℕ → ℝ → ℝ) (hw : ∀ i j, w i j 0 = 0) :
    (∑ j ∈ range (b + 1), ∑ i ∈ range (a + 1), w i j (coeff i j)) =
      w 0 0 1 + (if 2 ≤ a then w 2 0 (-1) else 0) +
        (if 1 ≤ b then (if 1 ≤ a then w 1 1 (-1) else 0) +
          (if 2 ≤ a then w 2 1 1 else 0) else 0) +
        (if 2 ≤ b then w 0 2 (-1) + (if 1 ≤ a then w 1 2 1 else 0) else 0) := by
  have hzero (i j : ℕ) (h : 2 < i ∨ 2 < j) : w i j (coeff i j) = 0 := by
    rw [show coeff i j = 0 by unfold coeff; split_ifs <;> first | rfl | omega, hw]
  have row (j : ℕ) := sum_degree_two a (fun i => w i j (coeff i j))
    (fun i hi => hzero i j (.inl hi))
  rw [sum_degree_two b _ (fun j hj => sum_eq_zero fun i _ => hzero i j (.inr hj))]
  simp only [row]
  norm_num [coeff, hw]

private lemma local_q (a b : ℕ) :
    (∑ j ∈ range (b + 1), ∑ i ∈ range (a + 1), coeff i j) =
      if a + b ≤ 1 then 1 else 0 := by
  rw [local_sum a b (fun _ _ z => z) (fun _ _ => rfl)]
  split_ifs <;> first | omega | norm_num

private lemma squarefree_on {n : ℕ} {s : Finset ℕ} (hn : n ≠ 0) (hs : n.primeFactors ⊆ s) :
    Squarefree n ↔ ∀ p ∈ s, n.factorization p ≤ 1 := by
  rw [Nat.squarefree_iff_factorization_le_one hn]
  refine ⟨fun h p _ => h p, fun h p => ?_⟩
  by_cases hp : p ∈ s
  · exact h p hp
  · rw [outside (fun h => hp (hs h))]
    exact zero_le_one

/-- The binary sieve on a discrete pair of positive bases. -/
theorem q_sieve {b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    (if good b c then (1 : ℝ) else 0) =
      ∑ k ∈ c.divisors, ∑ h ∈ b.divisors, g h k := by
  have hbc : good b c ↔ Squarefree (b * c) := by
    rw [good, Nat.squarefree_mul_iff]
    tauto
  rw [double_prod hb.ne' hc.ne' subset_union_left subset_union_right g (fun _ => coeff)
    (fun _ _ => g_prod)]
  simp_rw [local_q]
  simp only [prod_boole, hbc, squarefree_on (mul_pos hb hc).ne'
    (Nat.primeFactors_mul hb.ne' hc.ne').subset, Nat.factorization_mul hb.ne' hc.ne',
    Finsupp.add_apply]

private lemma cast_prod {n : ℕ} {s : Finset ℕ} (hn : n ≠ 0) (hs : n.primeFactors ⊆ s) :
    (∏ p ∈ s, (p : ℝ) ^ n.factorization p) = n := by
  rw [← prod_subset hs (fun p _ hp => by rw [outside hp, pow_zero])]
  exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm

private def cut (n : ℕ) := n.factorial ^ 2

private lemma cut_ne (n : ℕ) : cut n ≠ 0 := pow_ne_zero _ (Nat.factorial_pos n).ne'

private lemma cut_mem {h n : ℕ} (hh : h ≠ 0) (hle : h ≤ n) : h ∈ (cut n).divisors :=
  Nat.mem_divisors.mpr ⟨dvd_pow (Nat.dvd_factorial (Nat.pos_of_ne_zero hh) hle)
    (by decide : 2 ≠ 0), cut_ne n⟩

private lemma cut_support (n : ℕ) : (cut n).primeFactors ⊆ n.primesLE := by
  rw [cut, Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primesLE.mpr ⟨h.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp), h⟩

private lemma cut_two {p n : ℕ} (hp : p ∈ n.primesLE) : 2 ≤ (cut n).factorization p := by
  have h := Nat.prime_of_mem_primesLE hp
  apply (h.pow_dvd_iff_le_factorization (cut_ne n)).mp
  exact pow_dvd_pow_of_dvd (h.dvd_factorial.mpr (Nat.le_of_mem_primesLE hp)) 2

private lemma local_abs {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) {σ : ℝ} (hσ : 0 ≤ σ) :
    (∑ j ∈ range (a + 1), ∑ i ∈ range (a + 1),
      |coeff i j| / ((p : ℝ) ^ (i + j)) ^ σ) ≤ 1 + 5 * (1 / (p : ℝ) ^ (2 * σ)) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hpow : 1 / ((p : ℝ) ^ 3) ^ σ ≤ 1 / ((p : ℝ) ^ 2) ^ σ :=
    one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ hp' (by decide : 2 ≤ 3)) hσ)
  have htwo : (p : ℝ) ^ (2 * σ) = ((p : ℝ) ^ 2) ^ σ := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul (Nat.cast_nonneg p) 2 σ
  rw [local_sum a a (fun i j z => |z| / ((p : ℝ) ^ (i + j)) ^ σ) (by simp), htwo]
  norm_num [ha, show 1 ≤ a by omega]
  simp only [one_div] at hpow
  linarith

private lemma weighted_prod {h k : ℕ} {s : Finset ℕ} (σ : ℝ) (hh : h ≠ 0) (hk : k ≠ 0)
    (hs : h.primeFactors ⊆ s) (ks : k.primeFactors ⊆ s) :
    |g h k| / ((h : ℝ) * k) ^ σ = ∏ p ∈ s,
      |coeff (h.factorization p) (k.factorization p)| /
        ((p : ℝ) ^ (h.factorization p + k.factorization p)) ^ σ := by
  rw [g_prod hh hk hs ks, abs_prod, prod_div_distrib,
    Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  simp_rw [pow_add]
  rw [prod_mul_distrib, cast_prod hh hs, cast_prod hk ks]

private lemma cut_bound (n : ℕ) {σ : ℝ} (hσ : 1 < 2 * σ) :
    (∑ i ∈ (cut n).divisors ×ˢ (cut n).divisors, |g i.1 i.2| / ((i.1 : ℝ) * i.2) ^ σ) ≤
      Real.exp (∑' p : ℕ, 5 * (1 / (p : ℝ) ^ (2 * σ))) := by
  have hs := (Real.summable_one_div_nat_rpow.mpr hσ).mul_left 5
  rw [sum_product, sum_comm, double_prod (cut_ne n) (cut_ne n) (cut_support n) (cut_support n)
    (fun h k => |g h k| / ((h : ℝ) * k) ^ σ)
    (fun p i j => |coeff i j| / ((p : ℝ) ^ (i + j)) ^ σ) (fun _ _ => weighted_prod σ)]
  refine le_trans ?_ (Real.exp_le_exp.mpr (hs.sum_le_tsum n.primesLE (by intros; positivity)))
  refine le_trans ?_ (Real.prod_one_add_le_exp_sum n.primesLE
    (f := fun p => 5 * (1 / (p : ℝ) ^ (2 * σ))) (by intros; positivity))
  exact prod_le_prod₀ (by intros; positivity)
    (fun p hp => local_abs (Nat.prime_of_mem_primesLE hp) (cut_two hp) (by linarith))

private lemma weighted {σ : ℝ} (hσ : 1 < 2 * σ) :
    Summable fun i : Base => |g i.1 i.2| / ((i.1 : ℝ) * i.2) ^ σ := by
  refine summable_of_sum_le (c := Real.exp (∑' p : ℕ, 5 * (1 / (p : ℝ) ^ (2 * σ))))
    (fun i => by positivity) fun u => ?_
  let n := u.sup (fun i => max i.1 i.2)
  rw [← sum_filter_ne_zero]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)).trans (cut_bound n hσ)
  intro i hi
  obtain ⟨hi, hne⟩ := mem_filter.mp hi
  have hm : max i.1 i.2 ≤ n := le_sup (f := fun i => max i.1 i.2) hi
  obtain ⟨h, k⟩ := max_le_iff.mp hm
  exact mem_product.mpr ⟨cut_mem (fun he => hne (by simp [he])) h,
    cut_mem (fun he => hne (by simp [he])) k⟩

/-- Absolute convergence of the binary sieve for every real exponent above one half. -/
theorem summable_g_weighted {δ : ℝ} (hδ : 0 < δ) :
    Summable fun i : Base => |g i.1 i.2| / (((i.1 : ℝ) * (i.2 : ℝ)) ^ ((1 : ℝ) / 2 + δ)) :=
  weighted (by linarith)

theorem summable_abs_g_div (k : ℕ) : Summable fun h : ℕ => |g h k| / (h : ℝ) := by
  by_cases hk : k = 0
  · simp [hk]
  have hs := (weighted (σ := 1) (by norm_num)).comp_injective
    (show Function.Injective (fun h : ℕ => (h, k)) from fun _ _ h => (Prod.mk.inj h).1)
  apply (hs.mul_right (k : ℝ)).congr
  intro h
  simp only [Function.comp_apply, Real.rpow_one, div_mul_eq_div_div]
  exact div_mul_cancel₀ _ (by exact_mod_cast hk)

theorem summable_g_div (k : ℕ) : Summable fun h : ℕ => g h k / (h : ℝ) := by
  apply Summable.of_abs
  simpa only [abs_div, Nat.abs_cast] using summable_abs_g_div k

/-- The local density is zero from the second power of a prime in the fifth-power base. -/
private lemma local_wt {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (b : ℕ) :
    (∑ j ∈ range (b + 1), ∑ i ∈ range (a + 1), coeff i j / (p : ℝ) ^ i) =
      (1 - 1 / (p : ℝ) ^ 2) *
        (if b ≤ 1 then if b ≠ 0 then (p : ℝ) / (p + 1 : ℝ) else 1 else 0) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ha' : 1 ≤ a := by omega
  rw [local_sum a b (fun i _ z => z / (p : ℝ) ^ i) (by simp)]
  obtain rfl | rfl | hb : b = 0 ∨ b = 1 ∨ 2 ≤ b := by omega
  · norm_num [ha, ha']
    ring
  · norm_num [ha, ha']
    field_simp
    ring
  · norm_num [ha, ha', hb, show 1 ≤ b by omega, show ¬b ≤ 1 by omega]
    ring

private lemma cut_density {c n : ℕ} (hc : c ≠ 0) (hn : c ≤ n) :
    (∑ k ∈ c.divisors, ∑ h ∈ (cut n).divisors, g h k / (h : ℝ)) =
      (∏ p ∈ n.primesLE, (1 - 1 / (p : ℝ) ^ 2)) *
        (if Squarefree c then ∏ p ∈ c.primeFactors, (p : ℝ) / (p + 1 : ℝ) else 0) := by
  have hs : c.primeFactors ⊆ n.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hn, Nat.prime_of_mem_primeFactors hp⟩
  rw [double_prod (cut_ne n) hc (cut_support n) hs (fun h k => g h k / (h : ℝ))
    (fun p i j => coeff i j / (p : ℝ) ^ i) (by
      intro h k hh hk hsub ksub
      rw [g_prod hh hk hsub ksub, prod_div_distrib, cast_prod hh hsub])]
  calc
    _ = ∏ p ∈ n.primesLE, (1 - 1 / (p : ℝ) ^ 2) *
          (if c.factorization p ≤ 1 then
            if p ∈ c.primeFactors then (p : ℝ) / (p + 1 : ℝ) else 1 else 0) := by
      refine prod_congr rfl fun p hp => ?_
      rw [local_wt (Nat.prime_of_mem_primesLE hp) (cut_two hp)]
      simp only [← Finsupp.mem_support_iff, Nat.support_factorization]
    _ = _ := by
      rw [prod_mul_distrib, prod_ite_zero, ← prod_filter, filter_mem_eq_of_subset hs]
      simp only [squarefree_on hc hs]

private lemma prime_limit :
    Tendsto (fun n : ℕ => ∏ p ∈ n.primesLE, (1 - 1 / (p : ℝ) ^ 2))
      atTop (𝓝 (1 / zeta 2)) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => 1 / (n : ℝ) ^ 2
      map_one' := by simp
      map_zero' := by simp
      map_mul' := by
        intro m n
        simp [mul_pow, mul_comm] }
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
    simpa only [Real.rpow_two] using
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2))
  have he : (∑' n, f n) = zeta 2 := by
    change (∑' n : ℕ, 1 / (n : ℝ) ^ 2) = _
    rw [hs.tsum_eq_zero_add]
    simp [zeta]
  have hp : 0 < ∑' n, f n := hs.tsum_pos (fun _ => by positivity) 1 (by norm_num)
  have ht := (EulerProduct.eulerProduct_completely_multiplicative (f := f)
    hs.norm).comp (tendsto_add_atTop_nat 1)
  have hi := ht.inv₀ hp.ne'
  rw [he] at hi
  simp only [Function.comp_apply, prod_inv_distrib, inv_inv] at hi
  rw [one_div]
  exact hi

private lemma cut_limit (k : ℕ) :
    Tendsto (fun n : ℕ => ∑ h ∈ (cut n).divisors, g h k / (h : ℝ)) atTop
      (𝓝 (∑' h : ℕ, g h k / (h : ℝ))) := by
  have ht : Tendsto (fun n : ℕ => insert 0 (cut n).divisors) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone ?_ (fun h => ⟨h, ?_⟩)
    · intro a b hab
      exact insert_subset_insert 0 (Nat.divisors_subset_of_dvd (cut_ne b)
        (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial hab) 2))
    · by_cases hh : h = 0
      · exact mem_insert.mpr (.inl hh)
      · exact mem_insert.mpr (.inr (cut_mem hh le_rfl))
  have hs : Tendsto (fun s : Finset ℕ => ∑ h ∈ s, g h k / (h : ℝ)) atTop
      (𝓝 (∑' h : ℕ, g h k / (h : ℝ))) := (summable_g_div k).hasSum
  have hz (n : ℕ) : 0 ∉ (cut n).divisors :=
    fun h => (lt_irrefl 0) (Nat.pos_of_mem_divisors h)
  refine (hs.comp ht).congr fun n => ?_
  simp only [Function.comp_apply, sum_insert (hz n), g_zero_left, zero_div, zero_add]

/-- Density of admissible fourth-power bases at a fixed positive fifth-power base. -/
theorem wt_sieve {c : ℕ} (hc : 0 < c) :
    wt c = ∑ k ∈ c.divisors, ∑' h : ℕ, g h k / (h : ℝ) := by
  refine tendsto_nhds_unique ?_ (tendsto_finsetSum c.divisors (fun k _ => cut_limit k))
  have he : wt c = 1 / zeta 2 *
      (if Squarefree c then ∏ p ∈ c.primeFactors, (p : ℝ) / (p + 1 : ℝ) else 0) := by
    simp [wt, dens, mul_ite]
  rw [he]
  refine (prime_limit.mul_const _).congr' ?_
  filter_upwards [eventually_ge_atTop c] with n hn
  exact (cut_density hc.ne' hn).symm

private lemma min_sqrt_le {x σ : ℝ} (hx : 0 ≤ x) (hs : 1 / 2 ≤ σ) (ht : σ ≤ 1) :
    min x (Real.sqrt x) ≤ x ^ σ := by
  rcases le_total x 1 with h | h
  · exact (min_le_left _ _).trans (Real.self_le_rpow_of_le_one hx h ht)
  · rw [Real.sqrt_eq_rpow]
    exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_le h hs)

private lemma g_min_le {B D σ : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hs : 1 / 2 ≤ σ) (ht : σ ≤ 1) (i : Base) :
    |g i.1 i.2| * min (B / i.1) (Real.sqrt (B / i.1)) * min (D / i.2) (Real.sqrt (D / i.2)) ≤
      |g i.1 i.2| / ((i.1 : ℝ) * i.2) ^ σ * (B * D) ^ σ := by
  calc
    _ ≤ |g i.1 i.2| * (B / i.1) ^ σ * (D / i.2) ^ σ := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (min_sqrt_le (by positivity) hs ht)
        (abs_nonneg _)) (min_sqrt_le (by positivity) hs ht) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.div_rpow hB (Nat.cast_nonneg _), Real.div_rpow hD (Nat.cast_nonneg _),
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Real.mul_rpow hB hD]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The scale weights are summable even when the continuous fourth-power axis is unbounded. -/
theorem summable_g_min {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    Summable fun i : Base => |g i.1 i.2| * min (B / i.1) (Real.sqrt (B / i.1)) *
      min (D / i.2) (Real.sqrt (D / i.2)) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (g_min_le hB hD (by norm_num : (1 : ℝ) / 2 ≤ 1) le_rfl)
    ((weighted (σ := 1) (by norm_num)).mul_right _)

private lemma sum_tsum_snd_le {f : Base → ℝ} (s : Finset ℕ)
    (hf : Summable f) (hpos : ∀ i, 0 ≤ f i) :
    (∑ k ∈ s, ∑' h : ℕ, f (h, k)) ≤ ∑' i : Base, f i := by
  calc
    _ ≤ ∑' i : Base, f i.swap := by
      rw [hf.prod_symm.tsum_prod]
      exact hf.prod_symm.prod.sum_le_tsum s (fun k _ => tsum_nonneg fun h => hpos (h, k))
    _ = ∑' i : Base, f i := (Equiv.prodComm ℕ ℕ).tsum_eq f

/-- The box estimate with an arbitrary finite set of fifth-power divisors.
The constant on the right depends only on the chosen loss `δ`. -/
theorem sum_tsum_g_min_le (s : Finset ℕ) {B D δ : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    (∑ k ∈ s, ∑' h : ℕ, |g h k| * min (B / h) (Real.sqrt (B / h)) *
      min (D / k) (Real.sqrt (D / k))) ≤
      (∑' i : Base, |g i.1 i.2| / ((i.1 : ℝ) * i.2) ^ ((1 : ℝ) / 2 + δ)) *
        (B * D) ^ ((1 : ℝ) / 2 + δ) := by
  have hs := summable_g_min hB hD
  have hw := summable_g_weighted hδ
  refine (sum_tsum_snd_le s hs (fun _ => by positivity)).trans ?_
  rw [← hw.tsum_mul_right]
  exact hs.tsum_le_tsum
    (g_min_le (σ := 1 / 2 + δ) hB hD (by linarith) (by linarith))
    (hw.mul_right ((B * D) ^ ((1 : ℝ) / 2 + δ)))

end Chan.Cubic
