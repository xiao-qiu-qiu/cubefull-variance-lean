import ChanBlockProfile
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Autocorrelations of the two logarithmic coordinates
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
open MeasureTheory Set Filter
namespace Chan.Block

def logAxis (a b k c : ℝ) : Axis where
  lo := a
  hi := b
  loc := fun u => k * Real.log u + c
  meas := (measurable_const.mul Real.measurable_log).add measurable_const

lemma log_axis_corr {a k s x : ℝ} (b c : ℝ) (ha : 0 < a) (hk : 0 < k)
    (hs : 0 ≤ s) (hx : 0 < x) :
    autoCorr (logAxis a b k c) s (k * Real.log x) = ratio a b (Real.exp (s/k)) x := by
  unfold autoCorr Axis.op Axis.rev logAxis ratio
  apply D_congr ha.le
  intro u hu
  apply D_congr ha.le
  intro v hv
  have hu0 := ha.trans hu.1
  have hv0 := ha.trans hv.1
  have he : k*Real.log x + (k*Real.log u + c) = k*Real.log (x*u) + c := by
    rw [Real.log_mul hx.ne' hu0.ne']
    ring
  have he' : k*Real.log x + (k*Real.log u + c) + s =
      k*Real.log (Real.exp (s/k)*x*u) + c := by
    rw [Real.log_mul (by positivity) hu0.ne', Real.log_mul (by positivity) hx.ne',
      Real.log_exp]
    rw [mul_add k, mul_add k (s / k), mul_div_cancel₀ _ hk.ne']
    ring
  change window s (k*Real.log x + (k*Real.log u + c) + -(k*Real.log v + c)) = _
  rw [window_eq hs]
  have hm : (k*Real.log v + c) ∈ Ioc (k*Real.log x + (k*Real.log u + c))
      (k*Real.log x + (k*Real.log u + c) + s) ↔
      v ∈ Ioc (x*u) (Real.exp (s/k)*x*u) := by
    rw [mem_Ioc, mem_Ioc, he', he]
    simp only [add_lt_add_iff_right, add_le_add_iff_right, mul_lt_mul_iff_right₀ hk,
      mul_le_mul_iff_right₀ hk, Real.log_lt_log_iff (mul_pos hx hu0) hv0,
      Real.log_le_log_iff hv0 (mul_pos (mul_pos (Real.exp_pos _) hx) hu0)]
  simp only [indicator_apply, hm]

lemma ratio_zero {a b q x : ℝ} (ha : 0 < a) (hb : b ≤ 256*a)
    (hq : q ≤ 2) (hx : 0 < x) (hout : x ∉ Ioc (1/1024:ℝ) 1024) :
    ratio a b q x = 0 := by
  have hzero (u : ℝ) (hu : u ∈ Ioc a b) (v : ℝ) (hv : v ∈ Ioc a b) :
      v ∉ Ioc (x*u) (q*x*u) := by
    intro h
    have hu0 := ha.trans hu.1
    apply hout
    constructor
    · by_contra! he
      have hle : q*x*u ≤ 2*(1/1024)*(256*a) := by
        apply mul_le_mul _ (hu.2.trans hb) hu0.le (by norm_num)
        exact mul_le_mul hq he hx.le (by norm_num)
      linarith [hv.1, h.2]
    · by_contra! he
      have hgt : 1024*a < x*u := mul_lt_mul_of_pos_of_nonneg' he hu.1.le ha hx.le
      linarith [h.1, hv.2]
  have hD : D a b (fun _ => 0) = 0 := by simp [D]
  unfold ratio
  refine Eq.trans (D_congr ha.le (g := fun _ => 0) ?_) hD
  intro u hu
  refine Eq.trans (D_congr ha.le (g := fun _ => 0) ?_) hD
  exact fun v hv => indicator_of_notMem (hzero u hu v hv) _

/-- The Jacobian is used only on the support of the autocorrelation. -/
lemma corr_integral_le {a b k s : ℝ} (c : ℝ) (ha : 0 < a) (hb : b ≤ 256*a)
    (hk : 0 < k) (hk' : k ≤ 2) (hs : 0 ≤ s) (hq : Real.exp (s/k) ≤ 2) :
    (∫ z, (autoCorr (logAxis a b k c) s z)^2) ≤
      2048 * ∫ x in Ioc (1/1024:ℝ) 1024, (ratio a b (Real.exp (s/k)) x)^2 := by
  let S := Ioc (1/1024:ℝ) 1024
  let p (x : ℝ) := k * Real.log x
  let d (x : ℝ) := k * x⁻¹
  let A := logAxis a b k c
  let F (z : ℝ) := (autoCorr A s z)^2
  have hf : Test F := (autoCorr_test A s).sq
  have hi : Integrable F := (autoCorr_test A s).sq_int (autoCorr_int A hs)
  have hm : Measurable p := measurable_const.mul Real.measurable_log
  have hpos (x : ℝ) (hx : x ∈ S) : 0 < x :=
    lt_trans (show (0:ℝ) < 1/1024 by norm_num) hx.1
  have hd : ∀ x ∈ S, HasDerivWithinAt p (d x) S x := by
    intro x hx
    exact ((Real.hasDerivAt_log (hpos x hx).ne').const_mul k).hasDerivWithinAt
  have hp : InjOn p S := by
    intro x hx y hy he
    exact Real.log_injOn_pos (hpos x hx) (hpos y hy) (mul_left_cancel₀ hk.ne' he)
  have he (x : ℝ) (hx : 0 < x) : F (p x) = (ratio a b (Real.exp (s/k)) x)^2 :=
    congrArg (fun z : ℝ => z^2) (log_axis_corr b c ha hk hs hx)
  have hzero (y : ℝ) (hy : y ∉ p '' S) : F y = 0 := by
    let x := Real.exp (y/k)
    have hxy : p x = y := by
      dsimp [p, x]
      rw [Real.log_exp, mul_div_cancel₀ _ hk.ne']
    have hx : x ∉ S := fun hx => hy ⟨x, hx, hxy⟩
    rw [← hxy, he x (Real.exp_pos _), ratio_zero ha hb hq (Real.exp_pos _) hx, sq, zero_mul]
  have hint := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioc hd hp F).mp hi.integrableOn
  have hfin : IntegrableOn (fun x => F (p x)) S := (hf.comp hm).finite _
  calc
    _ = ∫ z in p '' S, F z := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ x in S, |d x| • F (p x) :=
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd hp F
    _ ≤ ∫ x in S, (2048:ℝ) * F (p x) := by
      refine setIntegral_mono_on hint (hfin.const_mul _) measurableSet_Ioc ?_
      intro x hx
      have hx0 := hpos x hx
      rw [smul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      dsimp [d]
      rw [abs_of_pos (by positivity), ← div_eq_mul_inv, div_le_iff₀ hx0]
      linarith [hx.1]
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun z : ℝ => 2048 * z)
        (setIntegral_congr_fun measurableSet_Ioc (fun x hx => he x (hpos x hx)))

lemma exp_control {h s k : ℝ} (hh : h ≤ 1/16) (hs : 0 ≤ s) (hsh : s ≤ 2*h)
    (hk : 1 ≤ k) : 1 ≤ Real.exp (s/k) ∧ Real.exp (s/k) ≤ 2 ∧ Real.exp (s/k)-1 ≤ 4*h := by
  have hz : 0 ≤ s/k := div_nonneg hs (by linarith)
  have hle := div_le_self hs hk
  have hlt : s/k < 1 := by linarith
  have he : Real.exp (s/k) ≤ 1 + 2*(s/k) := by
    refine (Real.exp_bound_div_one_sub_of_interval hz hlt).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-s/k)]
    nlinarith [mul_nonneg hz (show 0 ≤ 1 - 2*(s/k) by linarith)]
  exact ⟨Real.one_le_exp hz, by linarith, by linarith⟩

lemma log_control {b T L : ℝ} (hb : 0 < b) (hT : 0 < T) (hL : 0 < L)
    (hb' : b ≤ 64*(T+L)) :
    1 + Real.log (2+b) ≤ 64 * (1 + Real.log (2+T+L)) := by
  have h := Real.log_le_log (show 0 < 2+b by positivity)
    (show 2+b ≤ 64*(2+T+L) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 64 by norm_num),
    Real.log_nonneg (show 1 ≤ 2+T+L by linarith)]

def coeff (C h T L : ℝ) : ℝ :=
  2048 * C * (4*h) * (64*(1+Real.log (2+T+L)))^3

/-- Fixed witness from the ratio estimate shared by the two axes. -/
def RatioEstimate (C : ℝ) : Prop :=
  ∀ a b q : ℝ, 0 < a → a ≤ b → b ≤ 256*a → 1/2 ≤ b → 1 ≤ q → q ≤ 2 →
    (∫ x in Ioc (1/1024:ℝ) 1024, (ratio a b q x)^2) ≤
      C * (q-1) * b^2 * (1 + Real.log (2+b))^3

lemma corr_le {C h T L a b k s : ℝ} (c : ℝ) (hC : 0 < C) (hr : RatioEstimate C)
    (hT : 0 < T) (hL : 0 < L) (hh : h ≤ 1/16) (hs : 0 ≤ s) (hsh : s ≤ 2*h)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 256*a) (hb' : 1/2 ≤ b)
    (hmax : b ≤ 64*(T+L)) (hk : 1 ≤ k) (hk' : k ≤ 2) :
    (∫ z, (autoCorr (logAxis a b k c) s z)^2) ≤ coeff C h T L * b^2 := by
  obtain ⟨hq1, hq2, hq3⟩ := exp_control hh hs hsh hk
  have h0 : 0 ≤ h := by linarith
  have hb0 := ha.trans_le hab
  refine (corr_integral_le c ha hb (by linarith : 0 < k) hk' hs hq2).trans ?_
  have hlog := log_control hb0 hT hL hmax
  have hlog0 := Real.log_nonneg (show 1 ≤ 2+b by linarith)
  calc
    _ ≤ 2048 * (C * (Real.exp (s/k) - 1) * b^2 * (1 + Real.log (2+b))^3) :=
      mul_le_mul_of_nonneg_left (hr _ _ _ ha hab hb hb' hq1 hq2) (by norm_num)
    _ ≤ 2048 * (C * (4*h) * b^2 * (64 * (1 + Real.log (2+T+L)))^3) := by
      gcongr
    _ = _ := by unfold coeff; ring

end Chan.Block
