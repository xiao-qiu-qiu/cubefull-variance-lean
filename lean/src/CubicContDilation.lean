import CubicContDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Dilation of the continuous subtraction

A change of scale moves only one endpoint of an initial segment. We keep
a power majorant for the profile so that the same argument bounds both
individual boxes and the sum of the omitted pieces next to zero.
-/

noncomputable section
open MeasureTheory Set Filter

namespace Chan.Cubic.Cont

lemma add_Ioc {f : ℝ → ℝ} (hf : Regular f) {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) :
    (∫ x in Ioc a b, f x) + (∫ x in Ioc b d, f x) = ∫ x in Ioc a d, f x := by
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbd,
    ← intervalIntegral.integral_of_le (hab.trans hbd)]
  exact intervalIntegral.integral_add_adjacent_intervals (hf.interval ..) (hf.interval ..)

/-- Control the integral at the singular endpoint using an integrable power. -/
private lemma profile_bound {g : ℝ → ℝ} {p M a : ℝ} (hp : -1 < p) (ha : 0 < a)
    (hg : ∀ x : ℝ, 0 < x → |g x| ≤ M * x ^ p) :
    |∫ x in Ioc 0 a, g x| ≤ M * (a ^ (p+1) / (p+1)) := by
  have hi : IntegrableOn (fun x => x ^ p) (Ioc 0 a) :=
    (intervalIntegral.intervalIntegrable_rpow' hp).1
  have h : |∫ x in Ioc 0 a, g x| ≤ ∫ x in Ioc 0 a, M * x ^ p := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hi.const_mul M)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    exact hg x hx.1
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (f := fun x : ℝ => x ^ p) ha.le,
    integral_rpow (Or.inl hp), Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero] at h
  exact h

private lemma scaled_change {g : ℝ → ℝ} (hreg : Regular g) {p M a r : ℝ}
    (hp : -1 < p) (hp' : p ≤ 0) (hM : 0 ≤ M) (ha : 0 < a) (hr : 1 ≤ r)
    (hg : ∀ x : ℝ, 0 < x → |g x| ≤ M * x ^ p) :
    |r * (∫ x in Ioc 0 a, g x) - ∫ x in Ioc 0 (r*a), g x| ≤
      (1 / (p+1) + 1) * (r-1) * M * a ^ (p+1) := by
  have har : a ≤ r*a := le_mul_of_one_le_left ha.le hr
  have hedge : |∫ x in Ioc a (r*a), g x| ≤ M * a ^ p * (r*a-a) := by
    rw [← Real.norm_eq_abs, ← Real.volume_real_Ioc_of_le har]
    apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    intro x hx
    rw [Real.norm_eq_abs]
    exact (hg x (ha.trans hx.1)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx.1.le hp') hM)
  rw [← add_Ioc hreg ha.le har, ← sub_sub, ← sub_one_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (profile_bound hp ha hg)
    (sub_nonneg.mpr hr)) hedge).trans_eq ?_
  rw [Real.rpow_add_one ha.ne']
  ring

/-- For positive shifts, the dilation ratio is between one and 1+H/t. -/
lemma prefix_bound {t H c L p M : ℝ} (ht : 0 < t) (hH : 0 < H) (hL : 0 < L)
    (hp : -1 < p) (hp' : p ≤ 0) (hM : 0 ≤ M)
    (hg : ∀ x : ℝ, 0 < x → |profile t c x| ≤ M * x ^ p) :
    |∫ x in Ioc 0 L, diff H (period x c) t| ≤
      (1 / (p+1) + 1) * (H/t) * M * L ^ (p+1) := by
  let r := ((t+H)/t) ^ ((3 : ℝ)/4)
  have hz : 1 ≤ (t+H)/t := (one_le_div ht).mpr (by linarith)
  have hr : 1 ≤ r := Real.one_le_rpow hz (by norm_num)
  have hr0 := zero_lt_one.trans_le hr
  have hr' : r - 1 ≤ H/t := by
    have hrz : r ≤ (t+H)/t := Real.rpow_le_self_of_one_le hz (by norm_num)
    rw [add_div, div_self ht.ne'] at hrz
    linarith
  have he : t * r ^ ((4 : ℝ) / 3) = t + H := by
    rw [show r ^ ((4 : ℝ) / 3) = (t+H)/t by
      unfold r
      rw [← Real.rpow_mul (by positivity : 0 ≤ (t+H)/t),
        show (3 : ℝ)/4 * (4/3) = 1 by norm_num, Real.rpow_one]]
    field_simp
  have hsub : EqOn (profile (t+H) c) (fun x => profile t c (x/r)) (Ioc 0 L) := by
    intro x hx
    change saw ((t+H) / period x c) = saw (t / period (x/r) c)
    rw [period, period, Real.div_rpow hx.1.le hr0.le, div_mul_eq_mul_div,
      div_div_eq_mul_div, he]
  have ha := div_pos hL hr0
  have hb := div_le_self hL.le hr
  have h := scaled_change (regular_profile t c) hp hp' hM ha hr hg
  rw [mul_div_cancel₀ _ hr0.ne'] at h
  change |∫ x in Ioc 0 L, profile (t+H) c x - profile t c x| ≤ _
  rw [integral_sub ((regular_profile (t+H) c).on_Ioc ..) ((regular_profile t c).on_Ioc ..),
    setIntegral_congr_fun measurableSet_Ioc hsub, ← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_comp_div _ hr0.ne', zero_div, smul_eq_mul,
    intervalIntegral.integral_of_le ha.le]
  have hpp : 0 < p+1 := by linarith
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr' (by positivity)) hM)
    (Real.rpow_le_rpow ha.le hb hpp.le) (by positivity) (by positivity))

lemma saw_le_arg {u : ℝ} (hu : 0 ≤ u) : |saw u| ≤ u := by
  rw [saw, abs_of_nonpos (sub_nonpos.mpr (Int.floor_le u))]
  linarith only [show (0 : ℝ) ≤ ⌊u⌋ from Int.cast_nonneg (Int.floor_nonneg.mpr hu)]

private lemma saw_interpolate {u : ℝ} (hu : 0 ≤ u) :
    |saw u| ≤ u ^ ((5 : ℝ) / 8) := by
  rcases le_total u 1 with h | h
  · exact (saw_le_arg hu).trans (Real.self_le_rpow_of_le_one hu h (by norm_num))
  · exact (saw_bound _).trans (Real.one_le_rpow h (by norm_num))

private lemma interpolated_profile {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (x : ℝ)
    (hx : 0 < x) :
    |profile t c x| ≤ t ^ ((5 : ℝ) / 8) / c ^ ((25 : ℝ) / 24) * x ^ ((-5 : ℝ) / 6) := by
  refine (saw_interpolate (div_nonneg ht.le (period_pos hx hc).le)).trans_eq ?_
  rw [period, Real.div_rpow ht.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hc.le,
    show (4 : ℝ)/3 * (5/8) = 5/6 by norm_num, show (5 : ℝ)/3 * (5/8) = 25/24 by norm_num,
    show (-5 : ℝ)/6 = -(5/6) by norm_num, Real.rpow_neg hx.le, div_mul_eq_div_div_swap,
    div_eq_mul_inv _ (x ^ ((5 : ℝ)/6))]

/-- The gain at zero is summable in the fifth-power base even before truncation. -/
lemma low_bound {T H t c : ℝ} (hT : 1 ≤ T) (ht : T ≤ t) (hH : 0 < H) (hc : 0 < c) :
    |∫ x in Ioc 0 (1/2 : ℝ), diff H (period x c) t| ≤
      H / T ^ ((1 : ℝ)/3) * (7 / c ^ ((25 : ℝ)/24)) := by
  have hT0 := zero_lt_one.trans_le hT
  have ht0 := hT0.trans_le ht
  have h := prefix_bound ht0 hH (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num) (by norm_num) (by positivity) (interpolated_profile ht0 hc)
  rw [show (-5 : ℝ)/6 + 1 = 1/6 by norm_num, show (1 : ℝ)/(1/6) + 1 = 7 by norm_num] at h
  have hpow : t ^ ((5 : ℝ)/8) * T ^ ((1 : ℝ)/3) ≤ t := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT0.le ht
      (by norm_num : (0 : ℝ) ≤ 1/3)) (by positivity : 0 ≤ t ^ ((5 : ℝ)/8))).trans ?_
    rw [← Real.rpow_add ht0]
    exact Real.rpow_le_self_of_one_le (hT.trans ht) (by norm_num)
  have hs : H / t * t ^ ((5 : ℝ)/8) ≤ H / T ^ ((1 : ℝ)/3) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ ht0 (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow hH.le
  refine (h.trans (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)))).trans ?_
  convert mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 7 / c ^ ((25 : ℝ)/24))
    using 1
  ring

lemma initial_bound {H t L : ℝ} (ht : 0 < t) (hH : 0 < H) (hL : 0 < L) (c : ℝ) :
    |∫ x in Ioc 0 L, diff H (period x c) t| ≤ 2 * (H/t) * L := by
  have h := prefix_bound (c := c) (p := 0) (M := 1) ht hH hL (by norm_num) le_rfl
    zero_le_one (fun _ _ => by
      rw [Real.rpow_zero, one_mul]
      exact saw_bound _)
  norm_num at h
  exact h

lemma box_bound {H B t : ℝ} (ht : 0 < t) (hH : 0 < H) (hB : 0 < B) (c : ℝ) :
    |∫ x in Ioc B (2*B), diff H (period x c) t| ≤ 6 * (H/t) * B := by
  have hadd := add_Ioc (regular_diff H t c) hB.le (show B ≤ 2*B by linarith)
  rw [eq_sub_of_add_eq' hadd]
  refine (abs_sub _ _).trans ((add_le_add
    (initial_bound ht hH (by positivity : 0 < 2*B) c) (initial_bound ht hH hB c)).trans_eq ?_)
  ring

end Chan.Cubic.Cont

namespace Chan.Cubic

/-- Uniform size of the continuous subtraction on a dyadic box. -/
theorem localMean_bound : ∃ C : ℝ, 0 < C ∧ ∀ H B D t : ℝ,
    0 < t → 0 < H → H ≤ t → 1/2 ≤ B → 1/2 ≤ D →
    |localMean H B D t| ≤ C * (H/t) * B * D := by
  have hz := Chan.Diagonal.zeta_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨12 * (1 / zeta 2), by positivity, ?_⟩
  intro H B D t ht hH _ hB hD
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D := by linarith
  let s := Finset.Ioc ⌊D⌋₊ ⌊2*D⌋₊
  have hs : (s.card : ℝ) ≤ 2*D := by
    rw [show s.card = ⌊2*D⌋₊ - ⌊D⌋₊ from Nat.card_Ioc ..]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  unfold localMean
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _c ∈ s, (1 / zeta 2) * (6 * (H/t) * B) := by
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul, abs_of_nonneg (Diag.wt_nonneg c)]
      exact mul_le_mul (Diag.wt_le c) (Cont.box_bound ht hH hB0 c) (abs_nonneg _)
        (by positivity)
    _ ≤ 2*D * ((1 / zeta 2) * (6 * (H/t) * B)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

end Chan.Cubic
