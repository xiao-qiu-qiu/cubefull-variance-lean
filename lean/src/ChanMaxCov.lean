import ChanDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An upper bound for the covariance of two translated sawtooths

A Bezout shift fixes the first frequency and sends the second through a
complete grid. The total sawtooth on this grid has oscillation at most one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open MeasureTheory Finset
namespace Chan.Maximal

theorem measurable_saw : Measurable saw :=
  ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp Int.measurable_floor).sub measurable_id

theorem saw_diff_le (x y : ℝ) : |saw x - saw y| ≤ 1 := by
  unfold saw
  exact abs_le.mpr ⟨by linarith [Int.floor_le y, Int.lt_floor_add_one x],
    by linarith [Int.floor_le x, Int.lt_floor_add_one y]⟩

theorem saw_int (x : ℝ) (z : ℤ) : saw (x + z) = saw x := by
  unfold saw
  rw [Int.floor_add_intCast, Int.cast_add]
  ring

theorem saw_nat (x : ℝ) (n : ℕ) : saw (x + n) = saw x := by
  simpa only [Int.cast_natCast] using saw_int x n

def grid (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range k, saw (x + j * (1 / (k : ℝ)))

theorem grid_period {k : ℕ} (hk : 0 < k) :
    Function.Periodic (grid k) (1 / (k : ℝ)) := by
  intro x
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  let f := fun j : ℕ => saw (x + j * (1 / (k : ℝ)))
  have he : f k = f 0 := by
    dsimp [f]
    rw [mul_one_div, div_self hkr.ne', Nat.cast_zero, zero_mul, add_zero]
    simpa only [Nat.cast_one] using saw_nat x 1
  have aux := (sum_range_succ f k).symm.trans (sum_range_succ' f k)
  rw [he] at aux
  calc
    grid k (x + 1 / k) = ∑ j ∈ range k, f (j+1) := by
      refine sum_congr rfl fun j _ => ?_
      dsimp [f]
      rw [Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    _ = grid k x := (add_right_cancel aux).symm

private theorem grid_upper {k : ℕ} {x y : ℝ} (h : x ≤ y) :
    grid k x - grid k y ≤ k * (y - x) := by
  unfold grid
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _j ∈ range k, (y - x) := by
      refine sum_le_sum fun j _ => ?_
      have hfloor : (⌊x + j * (1 / (k : ℝ))⌋ : ℝ) ≤ ⌊y + j * (1 / (k : ℝ))⌋ := by
        exact_mod_cast Int.floor_mono (add_le_add_left h (j * (1 / (k : ℝ))))
      unfold saw
      linarith
    _ = _ := by simp [mul_sub]

private theorem grid_diff {k : ℕ} (hk : 0 < k) (x y : ℝ) :
    grid k x - grid k y ≤ 1 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  let z : ℤ := ⌊(y - x) * k⌋
  let r := y - z * (1 / (k : ℝ))
  have hr : (r - x) * k = (y - x) * k - z := by
    dsimp [r]
    field_simp
    ring
  have hlo : x ≤ r := by
    have hz : (z : ℝ) ≤ (y - x) * k := Int.floor_le _
    exact le_of_mul_le_mul_right (by linarith : x * (k : ℝ) ≤ r * k) hkr
  have hhi : (k : ℝ) * (r - x) ≤ 1 := by
    have hz : (y - x) * k < (z : ℝ) + 1 := Int.lt_floor_add_one _
    linarith
  have hp : grid k r = grid k y := (grid_period hk).sub_int_mul_eq z
  rw [← hp]
  exact (grid_upper hlo).trans hhi

theorem grid_osc {k : ℕ} (hk : 0 < k) (x y : ℝ) : |grid k x - grid k y| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨grid_diff hk x y, grid_diff hk y x⟩

def jump (n : ℕ) (t x : ℝ) : ℝ :=
  saw ((x + t) * n) - saw (x * n)

theorem jump_measurable (n : ℕ) (t : ℝ) : Measurable (jump n t) :=
  (measurable_saw.comp ((measurable_id.add_const t).mul_const (n : ℝ))).sub
    (measurable_saw.comp (measurable_id.mul_const (n : ℝ)))

theorem jump_bound (n : ℕ) (t x : ℝ) : |jump n t x| ≤ 1 := saw_diff_le _ _

theorem jump_period (n : ℕ) (t x : ℝ) : jump n t (x + 1) = jump n t x := by
  unfold jump
  rw [show (x + 1 + t) * n = (x + t) * n + n by ring,
      show (x + 1) * n = x * n + n by ring, saw_nat, saw_nat]

theorem jump_lower (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |jump n t x| ≤ jump n t x + 2 * t * n := by
  have h : x * (n : ℝ) ≤ (x+t)*n :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hfloor : (⌊x * (n : ℝ)⌋ : ℝ) ≤ ⌊(x+t)*n⌋ := by
    exact_mod_cast Int.floor_mono h
  unfold jump saw
  apply abs_le.mpr
  constructor
  · linarith
  · linarith [mul_nonneg ht (Nat.cast_nonneg (α := ℝ) n)]

theorem translate_unit {g : ℝ → ℝ} (hg : Function.Periodic g 1) (c : ℝ) :
    (∫ x in Set.Ioc (0 : ℝ) 1, g (x + c)) = ∫ x in Set.Ioc (0 : ℝ) 1, g x := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm (1 : ℝ) c] using hg.intervalIntegral_add_eq c 0

theorem jump_integrable (n : ℕ) (t : ℝ) :
    Integrable (jump n t) (volume.restrict (Set.Ioc 0 1)) :=
  Integrable.of_bound (jump_measurable n t).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact jump_bound _ _ _)

theorem jump_zero (n : ℕ) (t : ℝ) : (∫ x in Set.Ioc (0 : ℝ) 1, jump n t x) = 0 := by
  let g := fun x : ℝ => saw (x*n)
  have hp : Function.Periodic g 1 := by
    intro x
    dsimp [g]
    rw [add_mul, one_mul, saw_nat]
  have hi (c : ℝ) : Integrable (fun x => g (x + c)) (volume.restrict (Set.Ioc 0 1)) := by
    refine Integrable.of_bound
      (measurable_saw.comp ((measurable_id.add_const c).mul_const (n : ℝ))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    simpa [saw, g] using saw_diff_le ((x+c)*n) 0
  have hi0 : Integrable g (volume.restrict (Set.Ioc 0 1)) := by
    simpa only [add_zero] using hi 0
  change (∫ x in Set.Ioc (0 : ℝ) 1, g (x+t) - g x) = 0
  rw [integral_sub (hi t) hi0, translate_unit hp, sub_self]

/-- The shift fixes the n-th sawtooth and translates the m-th by one grid step. -/
private theorem bezout_shift {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k * Nat.gcd n m = n ∧
      ∃ (c : ℝ) (a b : ℤ), c * n = a ∧ c * m = 1 / (k : ℝ) + b := by
  let k := n / Nat.gcd n m
  have hd := Nat.gcd_dvd_left n m
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.gcd_pos_of_pos_left m hn)
  have he : k * Nat.gcd n m = n := Nat.div_mul_cancel hd
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (k : ℝ) * Nat.gcd n m = n := by exact_mod_cast he
  have hfrac : 1 / (k : ℝ) = (Nat.gcd n m : ℝ) / n := by
    rw [div_eq_div_iff hkr.ne' hnr.ne', one_mul, mul_comm]
    exact hr.symm
  have hz := congrArg (fun a : ℤ => (a : ℝ)) (Nat.gcd_eq_gcd_ab n m)
  push_cast at hz
  refine ⟨k, hk, he, (n.gcdB m : ℝ) / n, n.gcdB m, -n.gcdA m, ?_, ?_⟩
  · exact div_mul_cancel₀ _ hnr.ne'
  · rw [Int.cast_neg, hfrac]
    field_simp
    linarith

private theorem rotate_saw (x c r : ℝ) (m j : ℕ) (b : ℤ) (hc : c * m = r + b) :
    saw ((x+j*c)*m) = saw (x*m + j*r) := by
  have he : (x+j*c)*m = x*m + j*r + ↑((j : ℤ)*b) := by
    rw [add_mul, mul_assoc, hc, Int.cast_mul, Int.cast_natCast]
    ring
  rw [he, saw_int]

private theorem rotate_product {n m k : ℕ} {c : ℝ} {a b : ℤ}
    (ha : c * n = a) (hb : c * m = 1 / (k : ℝ) + b) (t x : ℝ) :
    (∑ j ∈ range k, jump n t (x+j*c) * jump m t (x+j*c)) =
      jump n t x * (grid k ((x+t)*m) - grid k (x*m)) := by
  have hfix (z : ℝ) (j : ℕ) : saw ((z+j*c)*n) = saw (z*n) := by
    simpa only [mul_zero, add_zero] using
      rotate_saw z c 0 n j a (ha.trans (zero_add _).symm)
  unfold grid
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold jump
  rw [add_right_comm x (j*c) t, hfix, hfix, rotate_saw _ _ _ _ _ b hb,
      rotate_saw _ _ _ _ _ b hb]

theorem prod_integrable (n m : ℕ) (t c : ℝ) :
    Integrable (fun x => jump n t (x+c) * jump m t (x+c))
      (volume.restrict (Set.Ioc 0 1)) := by
  have hm := ((jump_measurable n t).mul (jump_measurable m t)).comp (measurable_id.add_const c)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  change ‖jump n t (x+c) * jump m t (x+c)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (jump_bound _ _ _)).trans (jump_bound _ _ _)

theorem jump_prod_integrable (n m : ℕ) (t : ℝ) :
    Integrable (fun x => jump n t x * jump m t x) (volume.restrict (Set.Ioc 0 1)) := by
  simpa only [add_zero] using prod_integrable n m t 0

/-- Only an upper bound for the covariance is needed. Averaging over the
grid costs a factor of two but avoids computing the covariance exactly. -/
theorem covariance {n : ℕ} (hn : 0 < n) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Set.Ioc (0 : ℝ) 1, jump n t x * jump m t x) ≤ 2*t*Nat.gcd n m := by
  obtain ⟨k, hk, he, c, a, b, ha, hb⟩ := bezout_shift hn m
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : (k : ℝ) * Nat.gcd n m = n := by exact_mod_cast he
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let g := fun x : ℝ => jump n t x * jump m t x
  have hp : Function.Periodic g 1 := by
    intro x
    dsimp only [g]
    rw [jump_period, jump_period]
  have hi (j : ℕ) (_ : j ∈ range k) :
      Integrable (fun x => g (x+j*c)) μ := prod_integrable n m t (j*c)
  have hc : Integrable (fun _ : ℝ => 2*t*n) μ := integrable_const _
  apply le_of_mul_le_mul_left _ hkr
  calc
    (k : ℝ) * (∫ x, g x ∂μ) = ∑ _j ∈ range k, ∫ x, g x ∂μ := by simp
    _ = ∑ j ∈ range k, ∫ x, g (x+j*c) ∂μ :=
      sum_congr rfl fun j _ => (translate_unit hp (j*c)).symm
    _ = ∫ x, ∑ j ∈ range k, g (x+j*c) ∂μ := (integral_finsetSum _ hi).symm
    _ ≤ ∫ x, (jump n t x + 2*t*n) ∂μ := by
      refine integral_mono (integrable_finsetSum _ hi) ((jump_integrable n t).add hc) ?_
      intro x
      dsimp only [g, Pi.add_apply]
      rw [rotate_product ha hb]
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (grid_osc hk _ _)).trans (jump_lower n ht x)
    _ = 2*t*n := by
      rw [integral_add (jump_integrable n t) hc]
      rw [jump_zero, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul]
      norm_num
    _ = (k : ℝ) * (2*t*Nat.gcd n m) := by rw [← hr]; ring

end Chan.Maximal
