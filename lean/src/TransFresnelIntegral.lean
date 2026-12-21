import TransExp
import TransGaussianTail

/-!
# The Fresnel integral with finite endpoints

The parameter approaches the negative imaginary axis from the right.
The principal square root then picks the positive eighth-turn phase.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace Chan.Transition

private lemma fresnel_phase {a : ℝ} (ha : 0 < a) :
    (Complex.I * ((a⁻¹ : ℝ) : ℂ)) ^ (1/2 : ℂ) =
      exponential (1/8) / (Real.sqrt a : ℂ) := by
  have harg : Complex.I.arg + ((a⁻¹ : ℝ) : ℂ).arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (inv_nonneg.mpr ha.le), add_zero]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hI : Complex.I ^ (1/2 : ℂ) = exponential (1/8) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I, exponential]
    congr 1
    push_cast
    ring
  have hroot : (a : ℂ) ^ (1/2 : ℂ) = (Real.sqrt a : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
    norm_num
  rw [Complex.mul_cpow harg, hI, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ha.le,
    hroot, div_eq_mul_inv (exponential _)]

/-- The two truncation errors are uniform and depend separately on the two endpoints. -/
theorem fresnel_integral_asymm_le {a R₁ R₂ : ℝ}
    (ha : 0 < a) (h₁ : 0 < R₁) (h₂ : 0 < R₂) :
    ‖(∫ x in Set.Ioc (-R₁) R₂, exponential (a * x^2 / 2)) -
      exponential (1/8) / (Real.sqrt a : ℂ)‖ ≤
        1 / (Real.pi * a * R₁) + 1 / (Real.pi * a * R₂) := by
  let b (ε : ℝ) : ℂ := (ε : ℂ) - ((Real.pi * a : ℝ) : ℂ) * Complex.I
  have hnorm : ‖b 0‖ = Real.pi * a := by
    simp [b, Complex.norm_real]
    exact ha.le
  have hne : b 0 ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; positivity)
  have hratio : (Real.pi : ℂ) / b 0 = Complex.I * ((a⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_iff hne]
    unfold b
    push_cast
    have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
    calc
      _ = -(Real.pi : ℂ) * ((a : ℂ)⁻¹ * a) * Complex.I^2 := by
        rw [inv_mul_cancel₀ ha', Complex.I_sq]
        ring
      _ = _ := by ring
  have hslit : (Real.pi : ℂ) / b 0 ∈ Complex.slitPlane := by
    rw [hratio]
    right
    simp [Complex.mul_im, ha.ne']
  have hb : Tendsto b (𝓝[>] 0) (𝓝 (b 0)) := by
    have hc : Continuous b := by unfold b; fun_prop
    exact hc.continuousWithinAt
  have hpow := ((tendsto_const_nhds (x := (Real.pi : ℂ))).div hb hne).cpow
    (tendsto_const_nhds (x := (1/2 : ℂ))) hslit
  have hcont : Continuous fun c : ℂ =>
      ∫ x in Ioc (-R₁) R₂, Complex.exp (-c * (x : ℂ)^2) := by
    simp_rw [← intervalIntegral.integral_of_le (show -R₁ ≤ R₂ by linarith)]
    fun_prop
  have htail (R : ℝ) (hR : 0 < R) :
      Tendsto (fun ε => 1 / (‖b ε‖ * R)) (𝓝[>] 0) (𝓝 (1 / (‖b 0‖ * R))) :=
    tendsto_const_nhds.div (hb.norm.mul_const R) (mul_ne_zero (norm_ne_zero_iff.mpr hne) hR.ne')
  have hle := le_of_tendsto_of_tendsto ((hcont.continuousAt.tendsto.comp hb).sub hpow).norm
    ((htail R₁ h₁).add (htail R₂ h₂)) (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hpos : 0 < (b ε).re := by simpa [b] using (show 0 < ε from hε)
      exact Fresnel.gaussian_truncation_le hpos h₁ h₂)
  have hphase (x : ℝ) : Complex.exp (-b 0 * (x : ℂ)^2) = exponential (a * x^2 / 2) := by
    unfold b exponential
    congr 1
    push_cast
    ring
  simp only [hratio, fresnel_phase ha, hnorm, hphase] at hle
  exact hle

/-- Symmetric Fresnel truncation with a numerical constant. -/
theorem fresnel_integral_le {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ‖(∫ x in Set.Ioc (-R) R, exponential (a * x^2 / 2)) -
      exponential (1/8) / (Real.sqrt a : ℂ)‖ ≤ 1 / (a * R) := by
  apply (fresnel_integral_asymm_le ha hR hR).trans
  rw [← add_div, one_add_one_eq_two, mul_assoc, ← div_div, div_le_div_iff_of_pos_right
    (mul_pos ha hR), div_le_iff₀ Real.pi_pos, one_mul]
  exact Real.two_le_pi

theorem fresnel_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ a R : ℝ, 0 < a → 0 < R →
      ‖(∫ x in Set.Ioc (-R) R, exponential (a * x^2 / 2)) -
        exponential (1/8) / (Real.sqrt a : ℂ)‖ ≤ C / (a * R) :=
  ⟨1, one_pos, fun _ _ => fresnel_integral_le⟩

end Chan.Transition
