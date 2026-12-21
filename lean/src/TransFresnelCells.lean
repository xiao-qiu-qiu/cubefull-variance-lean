import TransExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
# Right endpoint sampling on a translated lattice

Use the cells with endpoints `k - z` and `k + 1 - z`. The two floor operations
move each end by less than one, so the endpoint correction is at most two.
-/

noncomputable section
open MeasureTheory Set

namespace Chan.Transition

private lemma phase_eq (x : ℝ) :
    exponential x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold exponential
  push_cast
  rw [mul_comm Complex.I]

lemma Fresnel.phase_norm (x : ℝ) : ‖exponential x‖ = 1 := by
  rw [phase_eq, Complex.norm_exp_I_mul_ofReal]

lemma Fresnel.phase_sub_le (u v : ℝ) :
    ‖exponential u - exponential v‖ ≤ 2 * Real.pi * |u - v| := by
  have he : exponential u = exponential (u - v) * exponential v := by
    unfold exponential
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, ← sub_one_mul, norm_mul, Fresnel.phase_norm, mul_one, phase_eq]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (u - v))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
  exact h

private lemma cell_variation {a R x y : ℝ} (ha : 0 < a)
    (hx : |x| ≤ 2 * R) (hy : |y| ≤ 2 * R) (hd : |x - y| ≤ 1) :
    ‖exponential (a * x^2 / 2) - exponential (a * y^2 / 2)‖ ≤ 4 * Real.pi * a * R := by
  apply (Fresnel.phase_sub_le _ _).trans
  have hsum : |x + y| ≤ 4 * R := (abs_add_le _ _).trans (by linarith)
  rw [show a * x^2 / 2 - a * y^2 / 2 = a * (x - y) * (x + y) / 2 by ring,
    abs_div, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * Real.pi * (a * 1 * (4 * R) / 2) := by gcongr
    _ = _ := by ring

private lemma unit_cell_le {f : ℝ → ℂ} (hf : Continuous f) {u v M : ℝ}
    (hlen : v - u = 1) (h : ∀ x ∈ Ioc u v, ‖f v - f x‖ ≤ M) :
    ‖f v - ∫ x in u..v, f x‖ ≤ M := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u) (b := v) (f := fun x => f v - f x) (C := M) (by
      rw [uIoc_of_le (show u ≤ v by linarith)]
      exact h)
  rwa [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const, hlen, one_smul, abs_one, mul_one] at hi

private lemma move_endpoints_le {f : ℝ → ℂ} (hf : Continuous f) (hn : ∀ x, ‖f x‖ = 1)
    {u v u' v' : ℝ} (hu : |u' - u| ≤ 1) (hv : |v' - v| ≤ 1) :
    ‖(∫ x in u..v, f x) - ∫ x in u'..v', f x‖ ≤ 2 := by
  have hshort {a b : ℝ} (hab : |b - a| ≤ 1) : ‖∫ x in a..b, f x‖ ≤ 1 := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (fun x _ => (hn x).le)).trans
    rwa [one_mul]
  rw [intervalIntegral.integral_interval_sub_interval_comm (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  exact (norm_sub_le _ _).trans ((add_le_add (hshort hu) (hshort hv)).trans_eq one_add_one_eq_two)

/-- Compare the shifted sum with the integral before taking the Fresnel main term. -/
theorem fresnel_sum_integral_le {a R z : ℝ} (ha : 0 < a) (hR : 1 ≤ R) (hz : R ≤ z) :
    ‖(∑ n ∈ Finset.Ioc ⌊z-R⌋₊ ⌊z+R⌋₊, exponential (a * ((n:ℝ)-z)^2 / 2)) -
      (∫ x in Set.Ioc (-R) R, exponential (a * x^2 / 2))‖ ≤ 2 + 12 * Real.pi * a * R^2 := by
  let f (x : ℝ) := exponential (a * x^2 / 2)
  let t (k : ℕ) := (k : ℝ) - z
  let m := ⌊z-R⌋₊
  let n := ⌊z+R⌋₊
  have hf : Continuous f := by unfold f exponential; fun_prop
  have hmn : m ≤ n := Nat.floor_mono (by linarith : z - R ≤ z + R)
  have hm : t m ≤ -R := by
    unfold t m
    linarith [Nat.floor_le (sub_nonneg.mpr hz)]
  have hm' : -R - 1 < t m := by
    unfold t m
    linarith [Nat.lt_floor_add_one (z - R)]
  have hn : t n ≤ R := by
    unfold t n
    linarith [Nat.floor_le (show 0 ≤ z + R by linarith)]
  have hn' : R - 1 < t n := by
    unfold t n
    linarith [Nat.lt_floor_add_one (z + R)]
  have hmove : ‖(∫ x in t m..t n, f x) - ∫ x in -R..R, f x‖ ≤ 2 :=
    move_endpoints_le hf (fun x => Fresnel.phase_norm (a * x^2 / 2))
      (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
  have hcell (k : ℕ) (hk : k ∈ Finset.Ico m n) :
      ‖f (t (k+1)) - ∫ x in t k..t (k+1), f x‖ ≤ 4 * Real.pi * a * R := by
    have hmono : Monotone t := fun _ _ h => sub_le_sub (Nat.cast_le.mpr h) le_rfl
    have hlo := hm'.trans_le (hmono (Finset.mem_Ico.mp hk).1)
    have hhi : t (k+1) ≤ R := (hmono (Nat.succ_le_of_lt (Finset.mem_Ico.mp hk).2)).trans hn
    have hlen : t (k+1) - t k = 1 := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      ring
    apply unit_cell_le hf hlen
    intro x hx
    obtain ⟨hxl, hxr⟩ := hx
    apply cell_variation ha (R := R) (x := t (k+1)) (y := x) <;> rw [abs_le] <;>
      constructor <;> linarith only [hlo, hhi, hlen, hxl, hxr, hR]
  have hsum : ‖(∑ k ∈ Finset.Ioc m n, f (t k)) - ∫ x in t m..t n, f x‖ ≤
      12 * Real.pi * a * R^2 := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, ← Finset.sum_Ico_add',
      ← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := t) hmn
        (fun _ _ => hf.intervalIntegrable _ _), ← Finset.sum_sub_distrib]
    apply (norm_sum_le_of_le _ hcell).trans
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hmn]
    have hcount : (n : ℝ) - m ≤ 3 * R := by
      unfold t at hn hm'
      linarith
    calc
      _ ≤ (3 * R) * (4 * Real.pi * a * R) := by gcongr
      _ = _ := by ring
  rw [← intervalIntegral.integral_of_le (show -R ≤ R by linarith), add_comm 2]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ x in t m..t n, f x) _).trans
    (add_le_add hsum hmove)

end Chan.Transition
