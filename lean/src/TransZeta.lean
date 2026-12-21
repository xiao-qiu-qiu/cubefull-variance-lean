import TransMellin

/-! The continuous density of the sawtooth sum for any exponent greater than one. -/

noncomputable section

open MeasureTheory Set

namespace Chan.Transition

/-- The reciprocal power substitution and the dilation give the factor
`t^(1/p) / p` in front of the Mellin transform at `-1/p`. -/
private lemma scaled_saw_mellin {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    HasMellin (fun b : ℝ => (saw (t * b ^ (-p)) : ℂ)) 1
      (riemannZeta ((1 / p : ℝ) : ℂ) * (↑(t ^ (1 / p : ℝ)) : ℂ)) := by
  let f (x : ℝ) : ℂ := saw x
  let s : ℝ := 1 / p
  have hp0 := zero_lt_one.trans hp
  have hs : 0 < s := one_div_pos.mpr hp0
  have hs' : s < 1 := (div_lt_one hp0).mpr hp
  have hm : HasMellin f (-(s : ℂ)) (riemannZeta s / s) :=
    saw_hasMellin (s := (s : ℂ)) hs hs'
  have harg : 1 / ((-p : ℝ) : ℂ) = -(s : ℂ) := by
    unfold s
    rw [Complex.ofReal_neg, div_neg, Complex.ofReal_div, Complex.ofReal_one]
  change HasMellin (fun b : ℝ => f (t * b ^ (-p))) 1 (riemannZeta s * (↑(t ^ s) : ℂ))
  constructor
  · apply (MellinConvergent.comp_rpow (f := fun x => f (t * x)) (neg_ne_zero.mpr hp0.ne')).mpr
    rw [harg]
    exact (MellinConvergent.comp_mul_left ht).mpr hm.1
  · rw [mellin_comp_rpow (fun x => f (t * x)) 1 (-p), harg,
      mellin_comp_mul_left f _ ht, neg_neg, ← Complex.ofReal_cpow ht.le, hm.2,
      abs_neg, abs_of_pos hp0, Complex.real_smul, smul_eq_mul,
      show p⁻¹ = s from (one_div p).symm]
    have hs0 := Complex.ofReal_ne_zero.mpr hs.ne'
    field_simp

private lemma saw_density_complex {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    IntegrableOn (fun b : ℝ => (saw (t / b ^ p) : ℂ)) (Ioi 0) ∧
    (∫ b : ℝ in Ioi 0, (saw (t / b ^ p) : ℂ)) =
      riemannZeta ((1 / p : ℝ) : ℂ) * (↑(t ^ (1 / p : ℝ)) : ℂ) := by
  have h := scaled_saw_mellin hp ht
  simp only [HasMellin, MellinConvergent, mellin, sub_self, Complex.cpow_zero, one_smul] at h
  have he : EqOn (fun b : ℝ => (saw (t * b ^ (-p)) : ℂ))
      (fun b => (saw (t / b ^ p) : ℂ)) (Ioi 0) := by
    intro b hb
    dsimp only
    rw [Real.rpow_neg (le_of_lt hb), div_eq_mul_inv]
  exact ⟨h.1.congr_fun he measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi he.symm).trans h.2⟩

/-- Absolute integrability of the continuous density on the positive half-line. -/
theorem saw_density_integrable {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    IntegrableOn (fun b : ℝ => saw (t / b ^ p)) (Ioi 0) :=
  (IntegrableOn.iff_ofReal (𝕜 := ℂ)).mpr (saw_density_complex hp ht).1

/-- The secondary density comes from the value of zeta in the critical strip. -/
theorem saw_density {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    (∫ b : ℝ in Ioi 0, saw (t / b ^ p)) =
      (riemannZeta ((1 / p : ℝ) : ℂ)).re * t ^ (1 / p : ℝ) := by
  have h := (saw_density_complex hp ht).2
  rw [integral_complex_ofReal] at h
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
    using congrArg Complex.re h

end Chan.Transition
