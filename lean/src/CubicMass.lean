import CubicKernel

/-! # Mass and concentration on integer cells -/

noncomputable section
open Set MeasureTheory Chan.Transition
namespace Chan.Cubic.Osc

variable {N : ℕ} {a b : ℝ} {g : ℝ → ℂ}

lemma ker_integral (hN : 0 < N) (hg : Continuous g) (a b : ℝ) :
    (∫ x in a..b, g x * ker N x) =
      ∑ k ∈ freq N, (wt N k : ℂ) * ∫ x in a..b, g x * exponential (-(k : ℝ) * x) := by
  simp_rw [ker_fourier hN, Finset.mul_sum, mul_left_comm (g _) (↑(wt N _) : ℂ) _]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
  intro k _
  exact (continuous_const.mul (hg.mul (cont_exp.comp
    (continuous_const.mul continuous_id')))).intervalIntegrable _ _

def edge (k : ℤ) (x : ℝ) := exponential (-(k : ℝ) * x) / (tau * ((-(k : ℝ) : ℝ) : ℂ))

lemma edge_integral {k : ℤ} (hk : k ≠ 0) (a b : ℝ) :
    (∫ x in a..b, exponential (-(k : ℝ) * x)) = edge k b - edge k a := by
  have hd (x : ℝ) : HasDerivAt (edge k) (exponential (-(k : ℝ) * x)) x := by
    have hd' : HasDerivAt (fun t : ℝ => -(k : ℝ) * t) (-(k : ℝ)) x := by
      simpa using (hasDerivAt_id' x).const_mul (-(k : ℝ))
    have hw := (exp_deriv hd').div_const (tau * ((-(k : ℝ) : ℝ) : ℂ))
    have hn : ((-(k : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr hk
    rw [mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero tau_ne hn)] at hw
    exact hw
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((cont_exp.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _)

lemma ker_mass (hN : 0 < N) (a : ℝ) : (∫ x in a..a+1, ker N x) = 1 := by
  have he := ker_integral hN (g := fun _ => 1) continuous_const a (a+1)
  simp only [one_mul, intervalIntegral.integral_ofReal] at he
  apply Complex.ofReal_injective
  rw [he, Finset.sum_eq_single_of_mem (0 : ℤ) (by simp [freq])]
  · simp [wt, exponential]
  intro k _ hk
  have h : (∫ x in a..a+1, exponential (-(k : ℝ) * x)) = 0 := by
    rw [edge_integral hk]
    unfold edge
    rw [mul_add, mul_one, exp_add, ← Int.cast_neg, exp_int, mul_one, sub_self]
  rw [h, mul_zero]

lemma ker_short (hN : 0 < N) (hn : ∀ x, ‖g x‖ = 1) (hs : |b-a| ≤ 1) :
    ‖∫ x in a..b, g x * ker N x‖ ≤ 1 := by
  wlog hab : a ≤ b
  · rw [intervalIntegral.integral_symm, norm_neg]
    exact this hN hn (by rwa [abs_sub_comm]) (le_of_not_ge hab)
  have hi := (cont_ker N).intervalIntegrable (μ := volume)
  refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hi a b)).trans ?_
  · refine Filter.Eventually.of_forall fun x _ => ?_
    rw [norm_mul, hn, one_mul, Complex.norm_real, Real.norm_of_nonneg (ker_nonneg _ _)]
  have hb : b ≤ a + 1 := by linarith [le_abs_self (b-a)]
  exact (intervalIntegral.integral_mono_interval le_rfl hab hb
    (Filter.Eventually.of_forall (ker_nonneg N)) (hi a (a+1))).trans_eq (ker_mass hN a)

private lemma cell_point {T : ℝ} (hT : 0 < T) (hN : T^2 ≤ N)
    (x : ℝ) (n : ℤ) (hx : |x - n| ≤ 1/2) :
    |x - n| * ker N x ≤ 1 / T * (ker N x + 1) := by
  have hn : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hb := (mul_le_mul_of_nonneg_left (ker_decay N x n hx) (sq_nonneg T)).trans
    (show T^2 * (1 / N) ≤ 1 by rw [← mul_div_assoc, mul_one, div_le_one hn]; exact hN)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hT]
  nlinarith only [mul_nonneg (sq_nonneg (T * |x - n| - 1)) (ker_nonneg N x), hb,
    mul_nonneg (mul_nonneg (abs_nonneg (x-n)) (ker_nonneg N x)) hT.le]

lemma cell_bound {M T : ℝ} (hM : 0 ≤ M) (hT : 0 < T) (hN : T^2 ≤ N)
    (hg : Continuous g) (hl : ∀ x y, ‖g x - g y‖ ≤ M * |x-y|) (n : ℤ) :
    ‖g n - (∫ x in (n : ℝ)-1/2..(n : ℝ)+1/2, g x * ker N x)‖ ≤ 2 * M / T := by
  have hn : 0 < N := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < T^2) hN)
  let a := (n : ℝ) - 1 / 2
  let b := (n : ℝ) + 1 / 2
  have hab : a ≤ b := by unfold a b; linarith
  have hm : (∫ x in a..b, ker N x) = 1 := by
    rw [show b = a+1 by unfold a b; ring, ker_mass hn]
  have hc : Continuous (fun x => (ker N x : ℂ)) := Complex.continuous_ofReal.comp (cont_ker N)
  have he : (∫ x in a..b, g n * ker N x) = g n := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hm,
      Complex.ofReal_one, mul_one]
  rw [← he, ← intervalIntegral.integral_sub (f := fun x => g n * ker N x)
    (g := fun x => g x * ker N x) ((continuous_const.mul hc).intervalIntegrable a b)
    ((hg.mul hc).intervalIntegrable a b)]
  have hi := (cont_ker N).intervalIntegrable (μ := volume) a b
  have hj : Continuous (fun x => M / T * (ker N x + 1)) :=
    continuous_const.mul ((cont_ker N).add continuous_const)
  refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_
    (hj.intervalIntegrable a b)).trans_eq ?_
  · refine Filter.Eventually.of_forall fun x hx => ?_
    have hx' : |x - n| ≤ 1/2 := by
      rcases (show (n:ℝ)-1/2 < x ∧ x ≤ (n:ℝ)+1/2 from hx) with ⟨hx₁,hx₂⟩
      rw [abs_le]
      constructor <;> linarith
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ker_nonneg _ _),
      norm_sub_rev]
    refine (mul_le_mul_of_nonneg_right (hl x n) (ker_nonneg N x)).trans ?_
    rw [mul_assoc, show M/T = M*(1/T) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cell_point hT hN x n hx') hM
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi
    intervalIntegrable_const, hm, intervalIntegral.integral_const, smul_eq_mul]
  unfold a b
  ring

end Chan.Cubic.Osc
