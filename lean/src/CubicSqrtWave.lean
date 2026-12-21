import CubicSqrtFejer
import CubicVdC
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Derivative tests for the square root sum on the Fejér grid

At positive frequencies up to M the first derivative fits inside a single
strip. Beyond M the absolute curvature is comparable to k / M².
-/

noncomputable section
open Finset

namespace Chan.Cubic.SqrtSpacing
open Chan.Transition

def points (M : ℝ) : Finset ℕ := Icc ⌈M⌉₊ ⌊2 * M⌋₊

variable {M x k : ℝ}

lemma points_card (hM : 0 < M) : ((points M).card : ℝ) ≤ 2 * M := by
  have hsub : points M ⊆ Icc 1 ⌊2 * M⌋₊ :=
    Icc_subset_Icc (Nat.one_le_ceil_iff.mpr hM) le_rfl
  have hcount : (points M).card ≤ ⌊2 * M⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  exact (Nat.cast_le.mpr hcount).trans (Nat.floor_le (by positivity))

lemma bounds (hM : 0 < M) {n : ℕ} (hn : n ∈ points M) :
    (n : ℝ) ∈ Set.Icc M (2 * M) :=
  ⟨(Nat.le_ceil M).trans (Nat.cast_le.mpr (mem_Icc.mp hn).1),
    (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))⟩

private lemma hull (hM : 0 < M) :
    Set.Icc (⌈M⌉₊ : ℝ) ⌊2 * M⌋₊ ⊆ Set.Icc M (2 * M) :=
  Set.Icc_subset_Icc (Nat.le_ceil M) (Nat.floor_le (by positivity))

lemma sqrt_upper (hM : 0 < M) (hx : x ≤ 2 * M) : Real.sqrt x ≤ 2 * Real.sqrt M := by
  rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hM.le]
  exact ⟨by positivity, by linarith⟩

private lemma product_range (hM : 0 < M) (hx : x ∈ Set.Icc M (2 * M)) :
    M ≤ Real.sqrt M * Real.sqrt x ∧ Real.sqrt M * Real.sqrt x ≤ 2 * M := by
  have hl := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.1) (Real.sqrt_nonneg M)
  have hu := mul_le_mul_of_nonneg_left (sqrt_upper hM hx.2) (Real.sqrt_nonneg M)
  rw [Real.mul_self_sqrt hM.le] at hl
  rw [mul_left_comm, Real.mul_self_sqrt hM.le] at hu
  exact ⟨hl, hu⟩

private def speed (M k x : ℝ) : ℝ := k / (8 * (Real.sqrt M * Real.sqrt x))

private lemma phase_deriv (M k : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => k * coord M y) (speed M k x) x := by
  unfold coord speed
  convert ((Real.hasDerivAt_sqrt hx.ne').div_const (4 * Real.sqrt M)).const_mul k using 1
  ring

private lemma speed_deriv (hM : 0 < M) (k : ℝ) (hx : 0 < x) :
    HasDerivAt (speed M k) (-(k / (16 * (Real.sqrt M * Real.sqrt x) * x))) x := by
  have hd := ((Real.hasDerivAt_sqrt hx.ne').const_mul (Real.sqrt M)).const_mul 8
  unfold speed
  convert (hasDerivAt_const x k).fun_div hd (by positivity) using 1
  rw [mul_pow, mul_pow, Real.sq_sqrt hx.le]
  field_simp
  ring

lemma trivial_bound (hM : 0 < M) (k : ℝ) : ‖wave (points M) M k‖ ≤ 2 * M := by
  unfold wave
  refine (norm_sum_le _ _).trans ?_
  simp only [exp_norm, sum_const, nsmul_eq_mul, mul_one]
  exact points_card hM

/-- The first derivative estimate at low positive frequencies. -/
theorem low (hk : 0 < k) (hkM : k ≤ M) : ‖wave (points M) M k‖ ≤ 16 * M / k := by
  have hM := hk.trans_le hkM
  have hs := hull hM
  calc
    _ ≤ 1 / (k / (16 * M)) := by
      refine vdc_first (a := ⌈M⌉₊) (b := ⌊2 * M⌋₊) (k := 0)
        (f := fun x => k * coord M x) (f' := speed M k)
        (by positivity) (fun x hx => phase_deriv M k (hM.trans_le (hs hx).1))
        (Or.inr ?_) ?_
      · intro x hx y _ hxy
        have hx' := hM.trans_le (hs hx).1
        exact div_le_div_of_nonneg_left hk.le (by positivity)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg M)) (by norm_num))
      · intro x hx
        obtain ⟨hl, hu⟩ := product_range hM (hs hx)
        have hden := hM.trans_le hl
        have hlow : k / (16 * M) ≤ speed M k x :=
          div_le_div_of_nonneg_left hk.le (by positivity) (by linarith)
        have hhigh : speed M k x ≤ 1 / 2 := by
          rw [speed, div_le_iff₀ (by positivity)]
          linarith
        simp only [Int.cast_zero, zero_add]
        exact ⟨hlow, by linarith⟩
    _ = _ := by rw [one_div_div]

private lemma curvature (hM : 0 < M) (hk : 0 < k) (hx : x ∈ Set.Icc M (2 * M)) :
    -(k / (16 * (Real.sqrt M * Real.sqrt x) * x)) ∈
      Set.Icc (-(4 * (k / (64 * M ^ 2)))) (-(k / (64 * M ^ 2))) := by
  have hx' := hM.trans_le hx.1
  obtain ⟨hl, hu⟩ := product_range hM hx
  have hlow := mul_le_mul hl hx.1 hM.le (hM.trans_le hl).le
  have hhigh := mul_le_mul hu hx.2 hx'.le (by positivity)
  constructor
  · apply neg_le_neg
    calc
      _ ≤ k / (16 * M ^ 2) := div_le_div_of_nonneg_left hk.le
        (by positivity) (by linarith only [hlow])
      _ = _ := by ring
  · exact neg_le_neg (div_le_div_of_nonneg_left hk.le (by positivity)
      (by linarith only [hhigh]))

/-- The second derivative estimate at high frequencies. -/
theorem high (hM : 0 < M) (hMk : M ≤ k) :
    ‖wave (points M) M k‖ ≤ 264 * Real.sqrt k := by
  have hk := hM.trans_le hMk
  have hs := hull hM
  have hroot : Real.sqrt (k / (64 * M ^ 2)) = Real.sqrt k / (8 * M) := by
    rw [Real.sqrt_div hk.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq hM.le,
      show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu : M / Real.sqrt k ≤ Real.sqrt k := by
    rw [div_le_iff₀ (by positivity), Real.mul_self_sqrt hk.le]
    exact hMk
  calc
    _ ≤ 8 * 4 * ((points M).card * Real.sqrt (k / (64 * M ^ 2)) +
        1 / Real.sqrt (k / (64 * M ^ 2))) := by
      refine vdc_second (a := ⌈M⌉₊) (b := ⌊2 * M⌋₊)
        (f := fun x => k * coord M x) (f' := speed M k)
        (f'' := fun x => -(k / (16 * (Real.sqrt M * Real.sqrt x) * x)))
        (by positivity) (by norm_num) ?_ ?_ (Or.inr ?_)
      · exact fun x hx => phase_deriv M k (hM.trans_le (hs hx).1)
      · exact fun x hx => speed_deriv hM k (hM.trans_le (hs hx).1)
      · exact fun _ hx => curvature hM hk (hs hx)
    _ ≤ 8 * 4 * (2 * M * (Real.sqrt k / (8 * M)) + 1 / (Real.sqrt k / (8 * M))) := by
      rw [hroot]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (points_card hM) (by positivity)) le_rfl) (by norm_num)
    _ = 8 * Real.sqrt k + 256 * (M / Real.sqrt k) := by field_simp; ring
    _ ≤ _ := by linarith only [hu]

end Chan.Cubic.SqrtSpacing
