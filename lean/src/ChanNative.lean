import ChanDefs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The real squarefull variance in native mathematical notation

The count uses positive integers only. We identify the real series with the
real part of the Riemann zeta function in its half-plane of absolute convergence.
Both Lebesgue integrals are shown to have integrable integrands independently
of the asymptotic formula.
-/

noncomputable section

open MeasureTheory Filter
open scoped Classical

namespace Chan

/-- The exact uniform statement used by the analytic proof. -/
def NativeCore : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      X^ε ≤ H → H ≤ X ^ ((1:ℝ)/4 - ε) →
      |variance X H / (V * H^((2:ℝ)/3)) - 1| < δ

theorem squarefull_iff_prime_sq_dvd (n : ℕ) :
    squarefull n ↔ ∀ p : ℕ, Nat.Prime p → p ∣ n → p^2 ∣ n := by
  constructor
  · intro h p hp hpn
    by_cases hn : n = 0
    · rw [hn]
      exact dvd_zero _
    exact (hp.pow_dvd_iff_le_factorization hn).mpr (h p (hp.mem_primeFactors hpn hn))
  · intro h p hmem
    obtain ⟨hp, hpn, hn⟩ := Nat.mem_primeFactors.mp hmem
    exact (hp.pow_dvd_iff_le_factorization hn).mp (h p hp hpn)

theorem Q_eq_native (y : ℝ) :
    Q y = (((Finset.Icc 1 ⌊y⌋₊).filter fun n =>
      ∀ p : ℕ, Nat.Prime p → p ∣ n → p^2 ∣ n).card : ℝ) := by
  have he := Finset.filter_congr (s := Finset.Icc 1 ⌊y⌋₊)
    (fun n _ => squarefull_iff_prime_sq_dvd n)
  rw [Q, he]

theorem zeta_eq_riemannZeta_re {s : ℝ} (hs : 1 < s) :
    zeta s = (riemannZeta (s : ℂ)).re := by
  have h : riemannZeta (s : ℂ) = (zeta s : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs : 1 < (s : ℂ).re),
      zeta, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  rw [h, Complex.ofReal_re]

private lemma count_mono : Monotone Q := by
  intro a b hab
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  exact Finset.filter_subset_filter squarefull
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hab))

private lemma count_nonneg (x : ℝ) : 0 ≤ Q x := Nat.cast_nonneg _

/-- Compactness bounds the shifted argument for every real H, with either sign. -/
theorem variance_integrand_integrable (X H : ℝ) :
    IntegrableOn (fun x : ℝ =>
      (Q (x + 2 * Real.sqrt x * H + H ^ 2) - Q x - K * H) ^ 2)
      (Set.Ioc X (2 * X)) := by
  let shift (x : ℝ) := x + 2 * Real.sqrt x * H + H ^ 2
  have hc : Continuous shift := by unfold shift; fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := X) (b := 2 * X)).bddAbove_image hc.continuousOn
  have hm : Measurable (fun x => (Q (shift x) - Q x - K * H) ^ 2) :=
    (((count_mono.measurable.comp hc.measurable).sub count_mono.measurable).sub
      measurable_const).pow_const _
  refine Measure.integrableOn_of_bounded (M := (Q B + Q (2 * X) + |K * H|)^2)
    (by simp [Real.volume_Ioc]) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hshift := count_mono (hB (Set.mem_image_of_mem shift (Set.Ioc_subset_Icc_self hx)))
  have hx' := count_mono hx.2
  have he : |Q (shift x) - Q x - K * H| ≤ Q B + Q (2 * X) + |K * H| := by
    apply abs_le.mpr
    constructor <;> linarith [count_nonneg (shift x), count_nonneg x, le_abs_self (K * H),
      neg_le_abs (K * H)]
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) he 2

/-- The same integrability statement with the prime-square count and zeta values. -/
theorem native_variance_integrable (X H : ℝ) :
    let count := fun y : ℝ => (((Finset.Icc 1 ⌊y⌋₊).filter fun n =>
      ∀ p : ℕ, Nat.Prime p → p ∣ n → p^2 ∣ n).card : ℝ)
    let Z := fun s : ℝ => (riemannZeta (s : ℂ)).re
    IntegrableOn (fun x : ℝ =>
      (count (x + 2 * Real.sqrt x * H + H^2) - count x - Z (3/2) / Z 3 * H)^2)
      (Set.Ioc X (2 * X)) := by
  simpa only [Q_eq_native, K, zeta_eq_riemannZeta_re (by norm_num : (1 : ℝ) < 3/2),
    zeta_eq_riemannZeta_re (by norm_num : (1 : ℝ) < 3)] using
    variance_integrand_integrable X H

/-- The sinc integrand is continuous at zero and bounded by u^(-5/3) on the tail. -/
theorem sinc_integrand_integrable :
    IntegrableOn (fun u : ℝ => Real.sinc (Real.pi * u)^2 * u ^ ((1 : ℝ)/3))
      (Set.Ioi 0) := by
  have hc : Continuous (fun u : ℝ => Real.sinc (Real.pi * u)^2 * u ^ ((1 : ℝ)/3)) :=
    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2).mul
      (Real.continuous_rpow_const (by norm_num))
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  refine ⟨hc.integrableOn_Ioc, ?_⟩
  have ht := integrableOn_Ioi_rpow_of_lt (a := (1 : ℝ)/3 - 2) (by norm_num) zero_lt_one
  apply ht.mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := zero_lt_one.trans hu
  have hp : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  have hsin : |Real.sinc (Real.pi * u)| ≤ 1 / u := by
    rw [Real.sinc_of_ne_zero (by positivity), abs_div, abs_of_pos (mul_pos Real.pi_pos hu')]
    exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hu'
      (le_mul_of_one_le_left hu'.le hp)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin 2
  rw [sq_abs] at hsq
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_sub hu', Real.rpow_two]
  refine (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hu'.le _)).trans_eq ?_
  ring

/-- Chan's first conjecture with a real starting point and only the leading term removed. -/
theorem native_of_core (sol : NativeCore) :
    let count := fun y : ℝ => (((Finset.Icc 1 ⌊y⌋₊).filter fun n =>
      ∀ p : ℕ, Nat.Prime p → p ∣ n → p^2 ∣ n).card : ℝ)
    let Z := fun s : ℝ => (riemannZeta (s : ℂ)).re
    ∀ ε : ℝ, 0 < ε →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
        X^ε ≤ H → H ≤ X ^ ((1:ℝ)/4 - ε) →
        |((∫ x in Set.Ioc X (2 * X),
            (count (x + 2 * Real.sqrt x * H + H^2) - count x -
              Z (3/2) / Z 3 * H)^2) / X) /
          ((4 * Z (4/3) / (3 * Z 2) *
            (∫ u in Set.Ioi (0:ℝ), Real.sinc (Real.pi * u)^2 * u ^ ((1:ℝ)/3))) *
            H^((2:ℝ)/3)) - 1| < δ := by
  simpa only [NativeCore, variance, Q_eq_native, K, V,
    zeta_eq_riemannZeta_re (by norm_num : (1 : ℝ) < 3/2),
    zeta_eq_riemannZeta_re (by norm_num : (1 : ℝ) < 3),
    zeta_eq_riemannZeta_re (by norm_num : (1 : ℝ) < 4/3),
    zeta_eq_riemannZeta_re (by norm_num : (1 : ℝ) < 2)] using sol

end Chan
