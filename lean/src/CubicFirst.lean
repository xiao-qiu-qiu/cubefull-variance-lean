import CubicPhase

/-! # An oscillatory correction to an approximate primitive -/

noncomputable section
open Set Chan.Transition
namespace Chan.Cubic.Osc

variable {a b : ℝ} {f p q : ℝ → ℝ}

lemma norm_restore (z w : ℂ) : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
  simpa only [sub_add_cancel] using norm_add_le (z - w) w

lemma corr_norm (z : ℂ) (hz : ‖z‖ = 1) (u : ℝ) : ‖z * (u : ℂ) / tau‖ ≤ |u| := by
  rw [norm_div, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_self (abs_nonneg _) tau_big

/-- The residual amplitude is the derivative of the correction, divided by 2πi. -/
lemma corrected (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (p x) x)
    (V : ℝ → ℂ) (w B : ℝ → ℝ)
    (h : ∀ x ∈ Icc a b, ∃ t d v : ℝ, HasDerivAt V (exponential (f x) * t) x ∧
      HasDerivAt w d x ∧ HasDerivAt B v x ∧ t + p x * w x = 1 ∧ |d| ≤ v) :
    ‖(∫ x in a..b, exponential (f x)) - (V b - V a)‖ ≤
      B b - B a + (|w b| + |w a|) := by
  let C (x : ℝ) := exponential (f x) * (w x : ℂ) / tau
  have hmain : ‖(∫ x in a..b, exponential (f x)) - ((V b + C b) - (V a + C a))‖ ≤
      B b - B a := by
    apply compare hab _ (fun x => V x + C x) B (phase_cont hf)
    intro x hx
    obtain ⟨t,d,v,hV,hw,hB,he,hv⟩ := h x hx
    refine ⟨_, v, hV.add (((exp_deriv (hf x hx)).mul hw.ofReal_comp).div_const tau), hB, ?_⟩
    have he' : (t : ℂ) + (p x : ℂ) * w x = 1 := by exact_mod_cast he
    have ht := tau_ne
    calc
      _ = ‖-(exponential (f x) * (d : ℂ) / tau)‖ := by
        congr 1
        rw [eq_sub_of_add_eq he']
        field_simp
        ring
      _ ≤ v := by rw [norm_neg]; exact (corr_norm _ (Fresnel.phase_norm _) _).trans hv
  have hc (x : ℝ) : ‖C x‖ ≤ |w x| := corr_norm _ (Fresnel.phase_norm _) _
  rw [add_sub_add_comm, ← sub_sub] at hmain
  exact (norm_restore _ (C b - C a)).trans
    (add_le_add hmain ((norm_sub_le _ _).trans (add_le_add (hc b) (hc a))))

lemma first_derivative (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (p x) x)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (q x) x)
    (hq : ∀ x ∈ Icc a b, 0 ≤ q x) {d : ℝ} (hd : 0 < d)
    (hg : ∀ x ∈ Icc a b, d ≤ |p x|) :
    ‖∫ x in a..b, exponential (f x)‖ ≤ 4 / d := by
  have h := corrected hab hf (fun _ => 0) (fun x => (p x)⁻¹) (fun x => -(p x)⁻¹) (by
    intro x hx
    have hx' := abs_pos.mp (hd.trans_le (hg x hx))
    have hi := (hp x hx).inv hx'
    refine ⟨0, _, _, by simpa using hasDerivAt_const x (0 : ℂ), hi, hi.neg,
      by rw [zero_add, mul_inv_cancel₀ hx'], ?_⟩
    exact (abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hq x hx)) (sq_nonneg (p x)))).le)
  simp only [sub_self, sub_zero] at h
  have hv (x : ℝ) (hx : x ∈ Icc a b) : |(p x)⁻¹| ≤ 1 / d := by
    rw [abs_inv, ← one_div]
    exact one_div_le_one_div_of_le hd (hg x hx)
  have ha := hv a (left_mem_Icc.mpr hab)
  have hb := hv b (right_mem_Icc.mpr hab)
  apply h.trans
  linarith only [ha, hb, le_abs_self ((p a)⁻¹), neg_le_abs ((p b)⁻¹),
    show 4 / d = 4 * (1 / d) by ring]

lemma slope_mono (hp : ∀ x ∈ Icc a b, HasDerivAt p (q x) x)
    (hq : ∀ x ∈ Icc a b, 0 ≤ q x) : MonotoneOn p (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hp x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hp x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hp x (interior_subset hx)).deriv]; exact hq x (interior_subset hx))

end Chan.Cubic.Osc
