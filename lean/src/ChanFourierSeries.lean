import ChanDefs
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Real sine polynomials for the centered fractional part.  The mean square of
the residual follows by finite orthogonality and the Basel sum.  The cosine
series of the second Bernoulli polynomial gives the shifted diagonal.
-/

noncomputable section
open Real MeasureTheory Filter Finset
open scoped Real Topology

namespace Chan.SmallFourier

def coef (m : ℕ) : ℝ := 1 / (π * m)

def sine (m : ℕ) (x : ℝ) : ℝ := sin (2 * π * m * x)

def poly (M : ℕ) (x : ℝ) : ℝ := ∑ m ∈ Icc 1 M, coef m * sine m x

def resid (M : ℕ) (x : ℝ) : ℝ := saw x + 1/2 - poly M x

def amplitude (z : ℝ) (m : ℕ) : ℝ := 2 * coef m * sin (π * m * z)

theorem coef_nonneg (m : ℕ) : 0 ≤ coef m := by
  unfold coef
  positivity

theorem coef_le {m : ℕ} (hm : 1 ≤ m) : coef m ≤ 1 / (m : ℝ) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  apply one_div_le_one_div_of_le hm'
  exact le_mul_of_one_le_left hm'.le (by linarith [one_le_pi_div_two] : 1 ≤ π)

theorem abs_amplitude {m : ℕ} (hm : 1 ≤ m) (z : ℝ) :
    |amplitude z m| ≤ 2 * (1 / (m : ℝ)) := by
  rw [amplitude, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (coef_nonneg m))]
  exact (mul_le_of_le_one_right (by have := coef_nonneg m; positivity)
    (abs_sin_le_one _)).trans (by gcongr; exact coef_le hm)

theorem continuous_sine (m : ℕ) : Continuous (sine m) := by
  unfold sine
  fun_prop

theorem continuous_poly (M : ℕ) : Continuous (poly M) := by
  unfold poly sine
  fun_prop

theorem periodic_resid (M : ℕ) : Function.Periodic (resid M) 1 := by
  intro x
  have hs : ∀ m, sine m (x + 1) = sine m x := by
    intro m
    rw [sine, sine, show 2 * π * (m : ℝ) * (x+1) = 2 * π * m * x + m * (2 * π) by ring,
      Real.sin_add_nat_mul_two_pi]
  simp only [resid, saw, Int.floor_add_one, Int.cast_add, Int.cast_one, poly, hs]
  ring

/-- A quantitative estimate for any series dominated by a multiple of the Basel series. -/
theorem sum_tail {f : ℕ → ℝ} {v K : ℝ} (hs : HasSum f v) (hf : f 0 = 0) (hK : 0 ≤ K)
    (hb : ∀ n : ℕ, 1 ≤ n → |f n| ≤ K / (n:ℝ)^2) {M : ℕ} (hM : 1 ≤ M) :
    |v - ∑ n ∈ Icc 1 M, f n| ≤ K / M := by
  apply le_of_tendsto ((hs.tendsto_sum_nat.sub tendsto_const_nhds).abs)
  filter_upwards [eventually_ge_atTop (M+1)] with N hN
  have hbase : ∑ n ∈ range (M+1), f n = ∑ n ∈ Icc 1 M, f n := by
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega : 1 ≤ M+1)]
    simp [hf]
  change |(∑ n ∈ range N, f n) - ∑ n ∈ Icc 1 M, f n| ≤ _
  rw [← hbase, ← sum_Ico_eq_sub _ hN]
  refine (abs_sum_le_sum_abs ..).trans ?_
  let g := fun n : ℕ => -(K / ((n:ℝ)-1))
  calc
    _ ≤ ∑ n ∈ Ico (M+1) N, (g (n+1) - g n) := by
      apply sum_le_sum
      intro n hn
      have hn' := (mem_Ico.mp hn).1
      have h : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      refine (hb n (by omega)).trans ?_
      simp only [g, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hpos : (0:ℝ) < n - 1 := by linarith
      have hn0 : (0:ℝ) < n := by linarith
      field_simp
      nlinarith
    _ = g N - g (M+1) := sum_Ico_sub _ hN
    _ ≤ K / M := by
      have h : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      simp only [g, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sub_neg_eq_add]
      exact add_le_of_nonpos_left (neg_nonpos.mpr (div_nonneg hK (by linarith)))

private theorem amplitude_sq (m : ℕ) (z : ℝ) :
    amplitude z m ^ 2 / 2 =
      (1 / (m:ℝ)^2 - 1 / (m:ℝ)^2 * cos (2 * π * m * Int.fract z)) / π^2 := by
  have hc : cos (2 * π * m * Int.fract z) = cos (2 * (π * m * z)) := by
    rw [Int.fract, show 2 * π * m * (z - ↑⌊z⌋) =
      2 * (π * m * z) - (↑((m:ℤ) * ⌊z⌋) : ℝ) * (2 * π) by push_cast; ring,
      cos_sub_int_mul_two_pi]
  rw [hc, cos_two_mul, show cos (π*m*z)^2 = 1 - sin (π*m*z)^2 by
    linarith [sin_sq_add_cos_sq (π*m*z)]]
  simp only [amplitude, coef, div_eq_mul_inv, mul_inv]
  ring

theorem diagonal_sum (z : ℝ) : HasSum (fun m : ℕ => amplitude z m ^ 2 / 2) (F z) := by
  have hc := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero
    (show Int.fract z ∈ Set.Icc 0 1 from ⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩)
  have hb := bernoulliFun_two (Int.fract z)
  unfold bernoulliFun at hb
  norm_num [Nat.factorial, hb] at hc
  have ht := (hasSum_zeta_two.sub hc).div_const (π ^ 2)
  convert ht using 1
  · funext m
    simpa only [one_div] using amplitude_sq m z
  · unfold F
    field_simp
    ring

theorem diagonal_tail {M : ℕ} (hM : 1 ≤ M) (z : ℝ) :
    |F z - ∑ m ∈ Icc 1 M, amplitude z m ^ 2 / 2| ≤ 2 / M := by
  apply sum_tail (diagonal_sum z) (by simp [amplitude]) (by norm_num) _ hM
  intro m hm
  rw [abs_of_nonneg (by positivity : 0 ≤ amplitude z m ^ 2 / 2)]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_amplitude hm z) 2
  rw [sq_abs] at h
  calc
    _ ≤ (2 * (1 / (m:ℝ)))^2 / 2 := by gcongr
    _ = _ := by ring

private theorem cos_mean_zero (a : ℝ) (ha : a ≠ 0) (hs : sin a = 0) :
    (∫ x : ℝ in 0..1, cos (a*x)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left cos ha, integral_cos]
  simp [hs]

private theorem end_sine (m : ℕ) : sin (2 * π * m) = 0 := by
  simpa [show 2 * π * m = (m:ℝ) * (2 * π) by ring] using sin_add_nat_mul_two_pi 0 m

private theorem sine_orthogonal {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ x : ℝ in 0..1, sine m x * sine n x) = if m = n then 1/2 else 0 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let a := 2 * π * m
  let b := 2 * π * n
  have ha : sin a = 0 := end_sine m
  have hb : sin b = 0 := end_sine n
  have hdiff : (∫ x : ℝ in 0..1, cos ((a-b)*x)) = if m = n then 1 else 0 := by
    split_ifs with h
    · subst n
      simp [a, b]
    · apply cos_mean_zero
      · unfold a b
        exact sub_ne_zero.mpr (fun he => h (Nat.cast_injective (mul_left_cancel₀
          (by positivity : (2:ℝ) * π ≠ 0) he)))
      · simp [sin_sub, ha, hb]
  have hsum : (∫ x : ℝ in 0..1, cos ((a+b)*x)) = 0 := by
    exact cos_mean_zero _ (by unfold a b; positivity) (by simp [sin_add, ha, hb])
  have he : (fun x => sine m x * sine n x) =
      fun x => (cos ((a-b)*x) - cos ((a+b)*x))/2 := by
    funext x
    change sin (a*x) * sin (b*x) = _
    rw [sub_mul, add_mul, cos_sub, cos_add]
    ring
  rw [he, intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable
      (by fun_prop) _ _), hdiff, hsum]
  split_ifs <;> norm_num

private theorem linear_sine {m : ℕ} (hm : 1 ≤ m) :
    (∫ x : ℝ in 0..1, (1/2-x) * sine m x) = coef m / 2 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let a := 2 * π * m
  have ha : 0 < a := by unfold a; positivity
  have hc : cos a = 1 := by
    simpa only [a, mul_comm (2*π) (m:ℝ)] using cos_nat_mul_two_pi m
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0:ℝ)) (b := 1) (u := fun x => 1/2 - x) (u' := fun _ => (-1:ℝ))
    (v := fun x => -cos (a*x) / a) (v' := sine m)
    (fun x _ => by simpa using (hasDerivAt_id' x).const_sub (1/2:ℝ))
    (fun x _ => by
      convert (((hasDerivAt_id' x).const_mul a).cos.neg.div_const a) using 1
      change sin (a*x) = _
      field_simp)
    (by exact intervalIntegrable_const) ((continuous_sine _).intervalIntegrable _ _)
  rw [hi]
  simp only [mul_one, hc, mul_zero, cos_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_neg,
    cos_mean_zero a ha.ne' (end_sine m)]
  unfold a coef
  ring

private theorem linear_poly (M : ℕ) :
    (∫ x : ℝ in 0..1, (1/2-x)*poly M x) = ∑ m ∈ Icc 1 M, coef m ^ 2 / 2 := by
  have he (x : ℝ) : (1/2-x) * poly M x =
      ∑ m ∈ Icc 1 M, coef m * ((1/2-x)*sine m x) := by
    unfold poly
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (by intros; unfold sine; apply Continuous.intervalIntegrable; fun_prop)]
  apply sum_congr rfl
  intro m hm
  rw [intervalIntegral.integral_const_mul, linear_sine (mem_Icc.mp hm).1]
  ring

private theorem sine_poly {M m : ℕ} (hm : m ∈ Icc 1 M) :
    (∫ x : ℝ in 0..1, sine m x * poly M x) = coef m / 2 := by
  have he (x : ℝ) : sine m x * poly M x =
      ∑ n ∈ Icc 1 M, coef n * (sine m x * sine n x) := by
    unfold poly
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (by intros; unfold sine; apply Continuous.intervalIntegrable; fun_prop)]
  rw [sum_eq_single_of_mem m hm]
  · rw [intervalIntegral.integral_const_mul, sine_orthogonal (mem_Icc.mp hm).1 (mem_Icc.mp hm).1,
      ite_eq_left rfl]
    ring
  · intro n hn hne
    rw [intervalIntegral.integral_const_mul, sine_orthogonal (mem_Icc.mp hm).1 (mem_Icc.mp hn).1,
      ite_eq_right (Ne.symm hne), mul_zero]

private theorem poly_sq (M : ℕ) :
    (∫ x : ℝ in 0..1, (poly M x)^2) = ∑ m ∈ Icc 1 M, coef m ^ 2 / 2 := by
  have he (x : ℝ) : poly M x ^ 2 =
      ∑ m ∈ Icc 1 M, coef m * (sine m x * poly M x) := by
    simp_rw [← mul_assoc, ← sum_mul]
    rw [sq]
    rfl
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (by
    intro m _
    exact (continuous_const.mul ((continuous_sine m).mul (continuous_poly M))).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro m hm
  rw [intervalIntegral.integral_const_mul, sine_poly hm]
  ring

private theorem linear_sq : (∫ x : ℝ in 0..1, (1/2-x)^2) = 1/12 := by
  have hd (x : ℝ) : HasDerivAt (fun t => (t-1/2)^3 / 3) ((1/2-x)^2) x := by
    convert ((((hasDerivAt_id' x).sub_const (1/2:ℝ)).pow 3).div_const 3) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

theorem resid_sq_mean {M : ℕ} (hM : 1 ≤ M) :
    (∫ x : ℝ in 0..1, resid M x ^ 2) ≤ 1 / M := by
  have hfull : HasSum (fun m : ℕ => coef m ^ 2/2) (1/12) := by
    convert hasSum_zeta_two.div_const (2 * π^2) using 1
    · funext n
      simp only [coef, div_eq_mul_inv, mul_inv]
      ring
    · field_simp
      ring
  have ht := sum_tail hfull (by simp [coef]) (K := 1) zero_le_one (by
    intro m hm
    rw [abs_of_nonneg (by positivity : 0 ≤ coef m ^ 2 / 2)]
    have hh := pow_le_pow_left₀ (coef_nonneg m) (coef_le hm) 2
    rw [div_pow, one_pow] at hh
    linarith [sq_nonneg (coef m)]) hM
  have he : (∫ x : ℝ in 0..1, resid M x ^ 2) =
      ∫ x : ℝ in 0..1, (1/2-x)^2 - 2*((1/2-x)*poly M x) + poly M x ^ 2 := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    simp only [resid, saw, Int.floor_eq_zero_iff.mpr ⟨hx.1.le, hx.2⟩, Int.cast_zero]
    ring
  have hp := continuous_poly M
  rw [he, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, linear_sq, linear_poly, poly_sq]
  linarith [(le_abs_self _).trans ht]

end Chan.SmallFourier
