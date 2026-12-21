import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Uniform truncation of a complex Gaussian

Integrating the derivative of `-exp (-b*x^2) / x` leaves a remainder
dominated by the inverse square, uniformly up to the imaginary axis.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace Chan.Transition.Fresnel

private lemma inv_sq_tail {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : ℝ => (x^2)⁻¹) (Ioi R) ∧
      (∫ x in Ioi R, (x^2)⁻¹) = R⁻¹ := by
  have hd : ∀ x ∈ Ici R, HasDerivAt (fun t : ℝ => -t⁻¹) ((x^2)⁻¹) x := by
    intro x hx
    simpa only [neg_neg] using! (hasDerivAt_inv (hR.trans_le hx).ne').neg
  have ht : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => by positivity) ht
  exact ⟨hi, by simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht⟩

private lemma gaussian_quotient_deriv (b : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -(Complex.exp (-b * (t : ℂ)^2) / (t : ℂ)))
      (2 * b * Complex.exp (-b * (x : ℂ)^2) +
        Complex.exp (-b * (x : ℂ)^2) / (x : ℂ)^2) x := by
  have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hd := ((hasDerivAt_pow 2 (x : ℂ)).const_mul (-b)).cexp
  convert (hd.fun_div (hasDerivAt_id' _) hne).neg.comp_ofReal using 1
  norm_num
  field_simp
  ring

/-- One tail costs at most the reciprocal of the parameter modulus times the radius. -/
private theorem gaussian_tail_le {b : ℂ} {R : ℝ} (hb : 0 < b.re) (hR : 0 < R) :
    ‖∫ x in Ioi R, Complex.exp (-b * (x : ℂ)^2)‖ ≤ 1 / (‖b‖ * R) := by
  let g (x : ℝ) := Complex.exp (-b * (x : ℂ)^2)
  have hg (x : ℝ) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [norm_cexp_neg_mul_sq, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg x)
  have hboundary (x : ℝ) (hx : 0 < x) : ‖g x / (x : ℂ)‖ ≤ x⁻¹ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, ← one_div]
    exact div_le_div_of_nonneg_right (hg x) hx.le
  have ht : Tendsto (fun x : ℝ => -(g x / (x : ℂ))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_neg]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_atTop.2 ⟨R, fun x hx => hboundary x (hR.trans_le hx)⟩)
      tendsto_inv_atTop_zero
  obtain ⟨hi, heval⟩ := inv_sq_tail hR
  have hpoint : ∀ᵐ x ∂volume.restrict (Ioi R), ‖g x / (x : ℂ)^2‖ ≤ (x^2)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hR.trans hx).le,
      ← one_div]
    exact div_le_div_of_nonneg_right (hg x) (sq_nonneg x)
  have hmeas : Measurable (fun x : ℝ => g x / (x : ℂ)^2) := by
    unfold g
    fun_prop
  have hrem : IntegrableOn (fun x : ℝ => g x / (x : ℂ)^2) (Ioi R) :=
    hi.mono' hmeas.aestronglyMeasurable hpoint
  have hrem_le := (norm_integral_le_of_norm_le hi hpoint).trans_eq heval
  have hmain : IntegrableOn (fun x => 2 * b * g x) (Ioi R) :=
    ((integrable_cexp_neg_mul_sq hb).const_mul (2 * b)).integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f' := fun x : ℝ => 2 * b * g x + g x / (x : ℂ)^2)
    (fun x hx => gaussian_quotient_deriv b (hR.trans_le hx)) (hmain.add hrem) ht
  rw [integral_add hmain hrem, integral_const_mul, zero_sub, neg_neg] at hftc
  have hnorm := (norm_sub_le _ _).trans (add_le_add (hboundary R hR) hrem_le)
  rw [← eq_sub_of_add_eq hftc, norm_mul, norm_mul, Complex.norm_two] at hnorm
  have hb' : 0 < ‖b‖ := norm_pos_iff.mpr (by intro he; simp [he] at hb)
  rw [mul_comm ‖b‖ R, ← div_div, one_div, le_div_iff₀ hb']
  change ‖∫ x in Ioi R, g x‖ * ‖b‖ ≤ R⁻¹
  linarith

/-- Truncate the full Gaussian at two independently chosen radii. -/
theorem gaussian_truncation_le {b : ℂ} {R₁ R₂ : ℝ}
    (hb : 0 < b.re) (h₁ : 0 < R₁) (h₂ : 0 < R₂) :
    ‖(∫ x in Ioc (-R₁) R₂, Complex.exp (-b * (x : ℂ)^2)) -
      ((Real.pi : ℂ) / b) ^ (1/2 : ℂ)‖ ≤ 1 / (‖b‖ * R₁) + 1 / (‖b‖ * R₂) := by
  have hi := integrable_cexp_neg_mul_sq hb
  have hdis := Iic_disjoint_Ioi (show -R₁ ≤ R₂ by linarith)
  rw [← integral_gaussian_complex hb,
    ← integral_add_compl (s := Ioc (-R₁) R₂) measurableSet_Ioc hi,
    compl_Ioc, setIntegral_union hdis measurableSet_Ioi hi.integrableOn hi.integrableOn,
    sub_add_cancel_left, norm_neg, ← integral_comp_neg_Ioi]
  simp only [Complex.ofReal_neg, neg_sq]
  exact (norm_add_le _ _).trans (add_le_add (gaussian_tail_le hb h₁) (gaussian_tail_le hb h₂))

end Chan.Transition.Fresnel
