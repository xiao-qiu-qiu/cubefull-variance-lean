import CubicContDilation

/-!
# A common majorant for the large-base tails

On either omitted axis the factor (x c)^(1/6) absorbs T² up to a factor
two. The remaining powers are summable in both coordinates. The argument
also covers the continuous range starting at x = 1/2.
-/

noncomputable section
open MeasureTheory Set Filter

namespace Chan.Cubic.Cont

structure Window (T H t : ℝ) : Prop where
  one_le_T : 1 ≤ T
  one_le_H : 1 ≤ H
  H_le : H ≤ T
  t_ge : T ≤ t
  t_le : t ≤ 2*T

variable {T H t : ℝ}

private lemma power_gain {x c : ℝ} (hT : 1 ≤ T) (hx : 1/2 ≤ x) (hc : 1 ≤ c)
    (hlarge : T^12 ≤ x ∨ T^12 ≤ c) :
    T^2 ≤ 2 * (x ^ ((1 : ℝ)/6) * c ^ ((1 : ℝ)/6)) := by
  have hx0 : 0 < x := by linarith
  have hc0 := zero_lt_one.trans_le hc
  have hxc : T^12 ≤ 2 * (x*c) := by
    rcases hlarge with h | h
    · exact h.trans ((le_mul_of_one_le_right hx0.le hc).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num)))
    · rw [← mul_assoc]
      exact h.trans (le_mul_of_one_le_left hc0.le (by linarith))
  have hu := Real.rpow_le_rpow (by positivity) hxc (by norm_num : (0 : ℝ) ≤ 1/6)
  rw [← Real.rpow_natCast_mul (zero_le_one.trans hT),
    show (↑(12 : ℕ) : ℝ) * (1/6) = 2 by norm_num, Real.rpow_two,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
    Real.mul_rpow hx0.le hc0.le] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity))

private lemma scale_gain (w : Window T H t) {x c : ℝ} (hx : 1/2 ≤ x) (hc : 1 ≤ c)
    (hlarge : T^12 ≤ x ∨ T^12 ≤ c) :
    5*T ≤ H / T ^ ((1 : ℝ)/3) * 10 * (x ^ ((1 : ℝ)/6) * c ^ ((1 : ℝ)/6)) := by
  have hT := zero_lt_one.trans_le w.one_le_T
  have h : T ≤ H / T ^ ((1 : ℝ)/3) * (2 * (x ^ ((1 : ℝ)/6) * c ^ ((1 : ℝ)/6))) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have ht : T * T ^ ((1 : ℝ)/3) ≤ T^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_one_le w.one_le_T (by norm_num)) hT.le
    have hg := power_gain w.one_le_T hx hc hlarge
    exact (ht.trans hg).trans (le_mul_of_one_le_left ((sq_nonneg _).trans hg) w.one_le_H)
  linear_combination 5 * h

lemma high_point (w : Window T H t) {x c : ℝ} (hx : 1/2 ≤ x) (hc : 1 ≤ c)
    (hlarge : T^12 ≤ x ∨ T^12 ≤ c) :
    |diff H (period x c) t| ≤
      H / T ^ ((1 : ℝ)/3) * (10 * (1 / x ^ ((7 : ℝ)/6) * (1 / c ^ ((3 : ℝ)/2)))) := by
  have hx0 : 0 < x := by linarith
  have hc0 := zero_lt_one.trans_le hc
  have hp := period_pos hx0 hc0
  have ht := zero_lt_one.trans_le (w.one_le_T.trans w.t_ge)
  have hH := zero_lt_one.trans_le w.one_le_H
  have hsize : |diff H (period x c) t| ≤ 5*T / period x c := by
    refine (abs_sub _ _).trans ((add_le_add
      (saw_le_arg (div_nonneg (add_pos ht hH).le hp.le))
      (saw_le_arg (div_nonneg ht.le hp.le))).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [w.H_le, w.t_le]) hp.le
  refine (hsize.trans (div_le_div_of_nonneg_right (scale_gain w hx hc hlarge) hp.le)).trans_eq ?_
  have hxpow : x ^ ((4 : ℝ)/3) = x ^ ((1 : ℝ)/6) * x ^ ((7 : ℝ)/6) := by
    rw [← Real.rpow_add hx0, show (1 : ℝ)/6 + 7/6 = 4/3 by norm_num]
  have hcpow : c ^ ((5 : ℝ)/3) = c ^ ((1 : ℝ)/6) * c ^ ((3 : ℝ)/2) := by
    rw [← Real.rpow_add hc0, show (1 : ℝ)/6 + 3/2 = 5/3 by norm_num]
  rw [period, hxpow, hcpow]
  field_simp

private lemma tail_integral {a : ℝ} (ha : 1/2 ≤ a) :
    (∫ x in Ioi a, x ^ ((-7 : ℝ)/6)) ≤ 12 := by
  have ha0 : 0 < a := by linarith
  have h : a ^ (-(1/6 : ℝ)) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num) ha (by norm_num)).trans ?_
    rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num), ← one_div]
    exact Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  rw [integral_Ioi_rpow_of_lt (by norm_num) ha0,
    show (-7 : ℝ)/6 + 1 = -(1/6) by norm_num]
  linarith

/-- Use a = N for the long fourth-power tail, and a = 1/2 for c > N. -/
lemma high_integral (w : Window T H t) {a c : ℝ} (ha : 1/2 ≤ a) (hc : 1 ≤ c)
    (hlarge : T^12 ≤ a ∨ T^12 ≤ c) :
    |∫ x in Ioi a, diff H (period x c) t| ≤
      H / T ^ ((1 : ℝ)/3) * (120 / c ^ ((3 : ℝ)/2)) := by
  have ha0 : 0 < a := by linarith
  have hc0 := zero_lt_one.trans_le hc
  have hT := zero_lt_one.trans_le w.one_le_T
  have hH := zero_lt_one.trans_le w.one_le_H
  let K := H / T ^ ((1 : ℝ)/3) * (10 / c ^ ((3 : ℝ)/2))
  have hi := integrableOn_Ioi_rpow_of_lt (a := (-7 : ℝ)/6) (by norm_num) ha0
  have h : |∫ x in Ioi a, diff H (period x c) t| ≤ ∫ x in Ioi a, K * x ^ ((-7 : ℝ)/6) := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hi.const_mul K)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    refine (high_point w (ha.trans (le_of_lt hx)) hc
      (hlarge.imp_left fun h => h.trans (le_of_lt hx))).trans_eq ?_
    rw [show (-7 : ℝ)/6 = -(7/6) by norm_num, Real.rpow_neg (ha0.trans hx).le]
    unfold K
    ring
  rw [integral_const_mul] at h
  refine (h.trans (mul_le_mul_of_nonneg_left (tail_integral ha)
    (by unfold K; positivity))).trans_eq ?_
  unfold K
  ring

end Chan.Cubic.Cont
