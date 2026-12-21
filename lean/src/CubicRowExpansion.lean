import CubicSieve
import CubicCut
import CubicRecover
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# From the joint sieve to lattice discrepancies

For each observed pair of bases the discrete sieve has finite support.
For each fifth-power base the density sieve is a finite sum of absolutely
summable columns. We carry out both expansions on the same product type
before dilating the two left-open, right-closed lattice intervals.
-/

noncomputable section
open MeasureTheory
namespace Chan.Cubic

private lemma q_hasSum {b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    HasSum (fun i : Base => if i.1 ∣ b ∧ i.2 ∣ c then g i.1 i.2 else 0)
      (if good b c then (1 : ℝ) else 0) := by
  let f (i : Base) := if i.1 ∣ b ∧ i.2 ∣ c then g i.1 i.2 else 0
  have hf : HasSum f (∑ i ∈ b.divisors ×ˢ c.divisors, f i) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    exact ite_eq_right fun h => hi (Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨h.1, hb.ne'⟩, Nat.mem_divisors.mpr ⟨h.2, hc.ne'⟩⟩)
  have he : (∑ i ∈ b.divisors ×ˢ c.divisors, f i) = if good b c then 1 else 0 := by
    rw [q_sieve hb hc, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun h hh => ?_
    exact ite_eq_left ⟨Nat.dvd_of_mem_divisors hh, Nat.dvd_of_mem_divisors hk⟩
  rw [he] at hf
  exact hf

private lemma wt_hasSum {c : ℕ} (hc : 0 < c) :
    HasSum (fun i : Base => if i.2 ∣ c then g i.1 i.2 / (i.1 : ℝ) else 0) (wt c) := by
  let f (k : ℕ) (i : Base) := if i.2 = k then g i.1 k / (i.1 : ℝ) else 0
  have hs (k : ℕ) : HasSum (f k) (∑' h : ℕ, g h k / (h : ℝ)) := by
    have hz : ∀ i, i ∉ Set.range (fun h : ℕ => (h, k)) → f k i = 0 := by
      intro i hi
      exact ite_eq_right fun h => hi ⟨i.1, Prod.ext rfl h.symm⟩
    refine ((Prod.mk_left_injective k).hasSum_iff hz).mp ?_
    simpa only [Function.comp_def, f, ite_true] using (summable_g_div k).hasSum
  rw [wt_sieve hc]
  refine (hasSum_sum (s := c.divisors) (fun k _ => hs k)).congr_fun fun i => ?_
  simp only [f, Finset.sum_ite_eq, Nat.mem_divisors, and_iff_left hc.ne']

private lemma lattice_pos {a b : ℝ} {n : ℕ} (hn : n ∈ lattice a b) : 0 < n :=
  (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1

/-- Exact dilation of the integer interval, including both floor operations. -/
private lemma lattice_multiples (B : ℝ) {h : ℕ} (hh : 0 < h) (f : ℝ → ℝ) :
    (∑ n ∈ lattice (B / h) (2 * (B / h)), f ((h : ℝ) * n)) =
      ∑ b ∈ lattice B (2 * B) with h ∣ b, f b := by
  have hm (n : ℕ) : n ∈ lattice (B / h) (2 * (B / h)) ↔ h * n ∈ lattice B (2 * B) := by
    rw [lattice, lattice, ← mul_div_assoc, Nat.floor_div_natCast, Nat.floor_div_natCast,
      Finset.mem_Ioc, Finset.mem_Ioc, Nat.div_lt_iff_lt_mul hh, Nat.le_div_iff_mul_le hh,
      Nat.mul_comm n h]
  refine Finset.sum_bij (fun n _ => h * n) ?_ ?_ ?_ ?_
  · exact fun n hn => Finset.mem_filter.mpr ⟨(hm n).mp hn, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hh he
  · intro b hb
    obtain ⟨hb, n, rfl⟩ := Finset.mem_filter.mp hb
    exact ⟨n, (hm n).mpr hb, rfl⟩
  · intro n _
    rw [Nat.cast_mul]

private lemma discrepancy_scaled {B : ℝ} (hb : 0 < B) {h : ℕ} (hh : 0 < h) (f : ℝ → ℝ) :
    Chan.D (B / h) (2 * (B / h)) (fun x => f ((h : ℝ) * x)) =
      (∑ b ∈ lattice B (2 * B) with h ∣ b, f b) -
        (h : ℝ)⁻¹ * ∫ x in Set.Ioc B (2 * B), f x := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have hi := intervalIntegral.integral_comp_mul_left (a := B / h) (b := 2 * (B / h)) f hp.ne'
  rw [smul_eq_mul, show (h : ℝ) * (2 * (B / h)) = 2 * B by field_simp,
    mul_div_cancel₀ B hp.ne',
    intervalIntegral.integral_of_le (by linarith [div_pos hb hp]),
    intervalIntegral.integral_of_le (by linarith)] at hi
  exact congrArg₂ (· - ·) (lattice_multiples B hh f) hi

/-- The contribution of a fixed observed fifth-power base to a sieve pair. -/
private def column (B : ℝ) (f : ℝ → ℝ → ℝ) (c : ℕ) (i : Base) : ℝ :=
  (∑ b ∈ lattice B (2 * B),
    (if i.1 ∣ b ∧ i.2 ∣ c then g i.1 i.2 else 0) * f b c) -
    (if i.2 ∣ c then g i.1 i.2 / (i.1 : ℝ) else 0) *
      ∫ x in Set.Ioc B (2 * B), f x c

private lemma column_hasSum (B : ℝ) (f : ℝ → ℝ → ℝ) {c : ℕ} (hc : 0 < c) :
    HasSum (column B f c)
      ((∑ b ∈ lattice B (2 * B), (if good b c then (1 : ℝ) else 0) * f b c) -
        wt c * ∫ x in Set.Ioc B (2 * B), f x c) := by
  exact (hasSum_sum (s := lattice B (2 * B)) fun b hb =>
    (q_hasSum (lattice_pos hb) hc).mul_right (f b c)).sub
      ((wt_hasSum hc).mul_right (∫ x in Set.Ioc B (2 * B), f x c))

private lemma weighted_row {B : ℝ} (hb : 0 < B) (D : ℝ) (f : ℝ → ℝ → ℝ) (h k : ℕ) :
    g h k * (∑ n ∈ lattice (D / k) (2 * (D / k)),
      Chan.D (B / h) (2 * (B / h)) (fun x => f ((h : ℝ) * x) ((k : ℝ) * n))) =
      ∑ c ∈ lattice D (2 * D), column B f c (h, k) := by
  rcases h.eq_zero_or_pos with rfl | hh
  · simp [column]
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [column]
  rw [lattice_multiples D hk (fun y =>
    Chan.D (B / h) (2 * (B / h)) (fun x => f ((h : ℝ) * x) y)),
    Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hkc : k ∣ c
  · rw [ite_eq_left hkc, discrepancy_scaled hb hh (fun x => f x c), mul_sub,
      Finset.sum_filter, Finset.mul_sum]
    simp only [column, hkc, and_true, ite_true, mul_ite, ite_mul, mul_zero, zero_mul,
      div_eq_mul_inv, mul_assoc]
  · simp [column, hkc]

/-- An unconditional sum over both sieve indices. The fourth-power coordinate
retains the continuous term even when its lattice interval is empty. -/
theorem row_expansion {B D : ℝ} (hb : 0 < B) (hd : 0 < D) (H t : ℝ) :
    HasSum (fun i : Base => g i.1 i.2 * row H B D i.1 i.2 t) (residual H B D t) := by
  let f (x y : ℝ) := diff H (period x y) t
  have hp : part H (box B D) t = ∑ c ∈ lattice D (2 * D), ∑ b ∈ lattice B (2 * B),
      (if good b c then (1 : ℝ) else 0) * f b c := by
    rw [part, box, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    simp only [lattice, base, f, ite_mul, one_mul, zero_mul]
  have hs := hasSum_sum (s := lattice D (2 * D))
    (fun c hc => column_hasSum B f (c := c) (Nat.cast_pos.mp (hd.trans (in_lattice hd.le hc).1)))
  rw [Finset.sum_sub_distrib, ← hp] at hs
  exact hs.congr_fun fun i => weighted_row hb D f i.1 i.2

end Chan.Cubic
