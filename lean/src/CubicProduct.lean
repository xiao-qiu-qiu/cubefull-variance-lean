import CubicMomentDefs
import Mathlib.NumberTheory.Divisors

/-!
# Collecting powers of finite Dirichlet polynomials

The coefficient of an integer product is independent of the real frequency.
At each multiplication the first factor fixes the other by cancellation.
-/

noncomputable section
open Finset
namespace Chan.Cubic
open Transition

lemma dp_lattice_bounds {x y : ℝ} {n : ℕ} (hn : n ∈ lattice x y) :
    0 < n ∧ x < n ∧ (n : ℝ) ≤ y := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
  have hp := lt_of_le_of_lt (Nat.zero_le _) hl
  exact ⟨hp, (Nat.floor_lt' hp.ne').mp hl, (Nat.le_floor_iff' hp.ne').mp hu⟩

private lemma dp_mem_lattice {x y : ℝ} {n : ℕ} (hx : 0 ≤ x)
    (hl : x < n) (hu : (n : ℝ) ≤ y) : n ∈ lattice x y :=
  mem_Ioc.mpr ⟨(Nat.floor_lt hx).mpr hl, Nat.le_floor hu⟩

private lemma dp_fiber_card (s : Finset (ℕ × ℕ)) {m : ℕ} (hm : 0 < m) :
    (s.filter fun i => i.1 * i.2 = m).card ≤ m.divisors.card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · rintro ⟨x, y⟩ h
    exact Nat.mem_divisors.mpr ⟨⟨y, (mem_filter.mp h).2.symm⟩, hm.ne'⟩
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' (he : x = x')
    subst x'
    have hxy : x * y = m := (mem_filter.mp h).2
    have hxy' : x * y' = m := (mem_filter.mp h').2
    have hx : 0 < x := Nat.pos_of_dvd_of_pos ⟨y, hxy.symm⟩ hm
    rw [Nat.eq_of_mul_eq_mul_left hx (hxy.trans hxy'.symm)]

private lemma dp_fiber_norm {s t : Finset ℕ} {w z : ℕ → ℂ} {q : ℕ}
    (hw : ∀ n ∈ s, ‖w n‖ ≤ 1) (hz : ∀ n ∈ t, ‖z n‖ ≤ (n.divisors.card : ℝ) ^ q)
    {m : ℕ} (hm : 0 < m) :
    ‖∑ i ∈ s ×ˢ t with i.1 * i.2 = m, w i.1 * z i.2‖ ≤
      (m.divisors.card : ℝ) ^ (q + 1) := by
  calc
    _ ≤ ∑ _i ∈ (s ×ˢ t).filter (fun i => i.1 * i.2 = m), (m.divisors.card : ℝ) ^ q := by
      apply norm_sum_le_of_le
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      obtain ⟨hx, hy⟩ := mem_product.mp hi
      have hd : i.2 ∣ m := ⟨i.1, he.symm.trans (mul_comm ..)⟩
      have hc := card_le_card (Nat.divisors_subset_of_dvd hm.ne' hd)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw _ hx)).trans
        ((hz _ hy).trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hc) q))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, pow_succ']
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (dp_fiber_card _ hm)) (by positivity)

private lemma dp_collect {s t u : Finset ℕ}
    (hs : ∀ i ∈ s, 0 < i) (ht : ∀ j ∈ t, 0 < j)
    (hu : ∀ i ∈ s ×ˢ t, i.1 * i.2 ∈ u) (w z : ℕ → ℂ) (r : ℝ) :
    (∑ i ∈ s, w i * exponential (r * Real.log i)) *
      (∑ j ∈ t, z j * exponential (r * Real.log j)) =
    ∑ m ∈ u, (∑ i ∈ s ×ˢ t with i.1 * i.2 = m, w i.1 * z i.2) *
      exponential (r * Real.log m) := by
  rw [sum_mul_sum, ← sum_product', ← sum_fiberwise_of_maps_to (g := fun i => i.1 * i.2) hu]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  obtain ⟨hx, hy⟩ := mem_product.mp hi
  have h₁ : (0 : ℝ) < i.1 := Nat.cast_pos.mpr (hs _ hx)
  have h₂ : (0 : ℝ) < i.2 := Nat.cast_pos.mpr (ht _ hy)
  rw [← he, Nat.cast_mul, Real.log_mul h₁.ne' h₂.ne', mul_add, exp_add]
  ring

/-- Product collection with a single coefficient vector for all real frequencies. -/
theorem log_power_coeff {x y : ℝ} (hx : 0 < x) {s : Finset ℕ}
    (hs : ∀ i ∈ s, x < i ∧ (i : ℝ) ≤ y) {w : ℕ → ℂ} (hw : ∀ i ∈ s, ‖w i‖ ≤ 1)
    (q : ℕ) :
    ∃ z : ℕ → ℂ, (∀ m ∈ lattice (x ^ (q + 1)) (y ^ (q + 1)),
        ‖z m‖ ≤ (m.divisors.card : ℝ) ^ q) ∧
      ∀ r : ℝ, (∑ i ∈ s, w i * exponential (r * Real.log i)) ^ (q + 1) =
        ∑ m ∈ lattice (x ^ (q + 1)) (y ^ (q + 1)), z m * exponential (r * Real.log m) := by
  induction q with
  | zero =>
    simp only [zero_add, pow_one, pow_zero]
    have hsub : s ⊆ lattice x y := fun i hi =>
      dp_mem_lattice hx.le (hs i hi).1 (hs i hi).2
    refine ⟨fun i => if i ∈ s then w i else 0, ?_, ?_⟩
    · intro m _
      by_cases h : m ∈ s
      · simpa only [ite_eq_left h] using hw m h
      · simp [h]
    · intro r
      rw [← sum_subset hsub (f := fun i =>
        (if i ∈ s then w i else 0) * exponential (r * Real.log i)) (by
          intro i _ hi
          rw [ite_eq_right hi, zero_mul])]
      exact sum_congr rfl fun i hi => by rw [ite_eq_left hi]
  | succ q ih =>
    obtain ⟨z, hz, he⟩ := ih
    let t := lattice (x ^ (q + 1)) (y ^ (q + 1))
    refine ⟨fun m => ∑ i ∈ s ×ˢ t with i.1 * i.2 = m, w i.1 * z i.2, ?_, ?_⟩
    · exact fun _ hm => dp_fiber_norm hw hz (dp_lattice_bounds hm).1
    · intro r
      rw [pow_succ', he]
      refine dp_collect (fun i hi => Nat.cast_pos.mp (hx.trans (hs i hi).1))
        (fun _ hj => (dp_lattice_bounds hj).1) ?_ w z r
      intro i hi
      obtain ⟨hi, hj⟩ := mem_product.mp hi
      obtain ⟨hl, hu⟩ := hs _ hi
      obtain ⟨_, hl', hu'⟩ := dp_lattice_bounds hj
      rw [pow_succ' x, pow_succ' y]
      apply dp_mem_lattice (by positivity) <;> rw [Nat.cast_mul]
      · exact (mul_lt_mul_of_pos_right hl (by positivity)).trans
          (mul_lt_mul_of_pos_left hl' (hx.trans hl))
      · exact mul_le_mul hu hu' (by positivity) ((hx.trans hl).le.trans hu)

end Chan.Cubic
