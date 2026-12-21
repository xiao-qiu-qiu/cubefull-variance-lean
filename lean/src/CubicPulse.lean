import CubicLogSum
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Short intervals and finite Fourier energy

The test function is a finite sum of translated intervals inside (0,1].
Parseval is used only to bound a finite collection of coefficients. The
energy on the other side is an exact finite sum of intersection lengths.
-/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Chan.Cubic.Average
open Transition

def overlap (d x y : ℝ) : ℝ := max (min (x + d) (y + d) - max x y) 0

private def pulses (s : Finset ℕ) (w : ℕ → ℝ) (z : ℕ → ℂ) (d x : ℝ) : ℂ :=
  ∑ n ∈ s, (Ioc (w n) (w n + d)).indicator (fun _ => z n) x

private lemma inside {x d : ℝ} (hx : 0 ≤ x ∧ x + d ≤ 1) :
    Ioc x (x + d) ⊆ Ioc 0 1 := Ioc_subset_Ioc hx.1 hx.2

private lemma pulses_mem (s : Finset ℕ) (w : ℕ → ℝ) (z : ℕ → ℂ) (d : ℝ) :
    MemLp (pulses s w z d) 2 (volume.restrict (Ioc 0 1)) := by
  unfold pulses
  exact memLp_finsetSum s fun i _ =>
    (memLp_const (z i)).indicator measurableSet_Ioc.nullMeasurableSet

private lemma intersection_length (d x y : ℝ) :
    volume.real (Ioc x (x + d) ∩ Ioc y (y + d)) = overlap d x y := by
  have h : Ioc x (x + d) ∩ Ioc y (y + d) =
      Ioc (max x y) (min (x + d) (y + d)) := by
    ext u
    simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  rw [h, Real.volume_real_Ioc, overlap]

private lemma pulses_energy (s : Finset ℕ) (w : ℕ → ℝ) (z : ℕ → ℂ) (d : ℝ)
    (hw : ∀ n ∈ s, 0 ≤ w n ∧ w n + d ≤ 1) :
    (∫ x in Ioc (0 : ℝ) 1, ‖pulses s w z d x‖ ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, overlap d (w i) (w j) * (z i * conj (z j)).re := by
  let J (i : ℕ) := Ioc (w i) (w i + d)
  let F (i j : ℕ) := (J i ∩ J j).indicator (fun _ => (z i * conj (z j)).re)
  have hJ (i j : ℕ) : MeasurableSet (J i ∩ J j) := measurableSet_Ioc.inter measurableSet_Ioc
  have hF (i j : ℕ) : Integrable (F i j) (volume.restrict (Ioc 0 1)) :=
    (integrable_const _).indicator (hJ i j)
  have he (x : ℝ) : ‖pulses s w z d x‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, F i j x := by
    have hsq := congrArg Complex.re (Complex.mul_conj' (pulses s w z d x)).symm
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hsq
    rw [hsq, pulses, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((J i).indicator (fun _ => z i) x * conj ((J j).indicator (fun _ => z j) x)).re = _
    by_cases hi : x ∈ J i <;> by_cases hj : x ∈ J j <;> simp [F, hi, hj]
  simp_rw [he]
  rw [integral_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => hF i j))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum s (fun j _ => hF i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : J i ∩ J j ⊆ Ioc 0 1 := inter_subset_left.trans (inside (hw i hi))
  unfold F
  rw [setIntegral_indicator (hJ i j),
    inter_eq_right.mpr hs, setIntegral_const, smul_eq_mul]
  exact congrArg (· * (z i * conj (z j)).re) (intersection_length d (w i) (w j))

private def factor (u d : ℝ) : ℂ := ∫ x in (0 : ℝ)..d, exponential (u * x)

private lemma factor_lower {u d : ℝ} (hd : 0 ≤ d) (hu : |u| * d ≤ 1 / 8) :
    d / 2 ≤ ‖factor u d‖ := by
  have hc : Continuous fun x : ℝ => exponential (u * x) := by unfold exponential; fun_prop
  have hi : IntervalIntegrable (fun x : ℝ => exponential (u * x)) volume 0 d :=
    hc.intervalIntegrable _ _
  refine le_trans ?_ (Complex.re_le_norm (factor u d))
  have he : (factor u d).re = ∫ x in (0 : ℝ)..d, (exponential (u * x)).re :=
    (intervalIntegral.intervalIntegral_re hi).symm
  rw [he]
  calc
    _ = ∫ _x in (0 : ℝ)..d, (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ _ := by
      have hcr : Continuous fun x : ℝ => (exponential (u * x)).re := Complex.continuous_re.comp hc
      apply intervalIntegral.integral_mono_on hd intervalIntegrable_const (hcr.intervalIntegrable _ _)
      intro x hx
      have he' (y : ℝ) : (exponential y).re = Real.cos (2 * Real.pi * y) := by
        rw [exponential, ← Complex.exp_ofReal_mul_I_re]
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [he', ← Real.cos_abs, ← Real.cos_pi_div_three]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_mul, abs_of_nonneg hx.1]
      have hb := (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg u)).trans hu
      exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * Real.pi)).trans
        (by linarith [Real.pi_pos])

private lemma pulse_integral (u d v : ℝ) (z : ℂ) (hd : 0 ≤ d) (hv : 0 ≤ v ∧ v + d ≤ 1) :
    (∫ x in Ioc (0 : ℝ) 1, (Ioc v (v + d)).indicator
        (fun x => z * exponential (u * x)) x) =
      z * exponential (u * v) * factor u d := by
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (inside hv),
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hd)]
  have he := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := d)
    (fun x => z * exponential (u * x)) v
  rw [add_zero] at he
  rw [← he]
  simp_rw [mul_add, exp_add, ← mul_assoc]
  rw [intervalIntegral.integral_const_mul, factor]

private lemma pulse_coeff (s : Finset ℕ) (w : ℕ → ℝ) (z : ℕ → ℂ) (d : ℝ)
    (hw : ∀ n ∈ s, 0 ≤ w n ∧ w n + d ≤ 1) (hd : 0 ≤ d) (m : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (pulses s w z d) m =
      (∑ n ∈ s, z n * exponential (-(m : ℝ) * w n)) * factor (-(m : ℝ)) d := by
  let u := -(m : ℝ)
  let F (n : ℕ) := (Ioc (w n) (w n + d)).indicator (fun x => z n * exponential (u * x))
  have hi (n : ℕ) : Integrable (F n) (volume.restrict (Ioc 0 1)) := by
    have hc : Continuous fun x : ℝ => z n * exponential (u * x) := by unfold exponential; fun_prop
    exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioc
  have he (x : ℝ) : fourier (-m) (x : AddCircle (1 - 0 : ℝ)) • pulses s w z d x =
      ∑ n ∈ s, F n x := by
    have hchar : fourier (-m) (x : AddCircle (1 - 0 : ℝ)) = exponential (u * x) := by
      rw [fourier_coe_apply, exponential]
      unfold u
      push_cast
      congr 1
      ring
    rw [hchar, smul_eq_mul, pulses, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hx : x ∈ Ioc (w n) (w n + d) <;> simp [F, hx, mul_comm]
  rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le zero_le_one]
  simp_rw [he]
  rw [sub_zero, div_one, one_smul, integral_finsetSum s (fun n _ => hi n), Finset.sum_mul]
  exact Finset.sum_congr rfl fun n hn => pulse_integral u d (w n) (z n) hd (hw n hn)

/-- Bessel's inequality for any finite set of frequency offsets with a common center. -/
theorem pulse_bessel (s t : Finset ℕ) (w : ℕ → ℝ) (z : ℕ → ℂ) {d : ℝ}
    (hw : ∀ n ∈ s, 0 ≤ w n ∧ w n + d ≤ 1) (hd : 0 ≤ d) (r : ℕ)
    (ht : ∀ m ∈ t, |(m : ℝ) - r| * d ≤ 1 / 8) :
    (∑ m ∈ t, ‖∑ n ∈ s, z n * exponential (((m : ℝ) - r) * w n)‖ ^ 2 * (d / 2) ^ 2) ≤
      ∑ i ∈ s, ∑ j ∈ s, overlap d (w i) (w j) * (z i * conj (z j)).re := by
  let k (m : ℕ) : ℤ := (r : ℤ) - m
  have hk : Set.InjOn k ↑t := by intro i _ j _ he; unfold k at he; omega
  have hp := hasSum_sq_fourierCoeffOn zero_lt_one (pulses_mem s w z d)
  have hb := hp.summable.sum_le_tsum (t.image k) (fun _ _ => sq_nonneg _)
  rw [hp.tsum_eq, Finset.sum_image hk, sub_zero, inv_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one, pulses_energy s w z d hw] at hb
  refine le_trans (Finset.sum_le_sum fun m hm => ?_) hb
  have he : -(k m : ℝ) = (m : ℝ) - r := by unfold k; push_cast; ring
  rw [pulse_coeff s w z d hw hd, he, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (factor_lower hd (ht m hm)) 2) (sq_nonneg _)

end Chan.Cubic.Average
