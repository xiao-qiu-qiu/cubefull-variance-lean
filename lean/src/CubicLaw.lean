import CubicPrimitive
import CubicShiftLimit
import ChanNative

/-! Both centerings for the original cube-full counting function. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Classical
namespace Chan.Cubic

def oneTerm (H t : ℝ) := count ((t+H)^3) - count (t^3) - K₃*H

lemma increment_formula (H t : ℝ) :
    incr H t = oneTerm H t - C₄ * ((t+H)^((3:ℝ)/4) - t^((3:ℝ)/4)) := by
  unfold oneTerm incr centered
  ring

lemma count_native (x : ℝ) : count x = (((Finset.Icc 1 ⌊x⌋₊).filter fun n =>
    ∀ p : ℕ, Nat.Prime p → p ∣ n → p^3 ∣ n).card : ℝ) := by
  have h := Finset.filter_congr (s := Finset.Icc 1 ⌊x⌋₊) (fun n _ => full_iff n)
  rw [count,h]

lemma shift_eq (T H u : ℝ) :
    draw T H u + drift T H u = oneTerm H (T*u) / H^((3:ℝ)/8) := by
  unfold draw drift
  rw [increment_formula,← add_div,sub_add_cancel]

lemma oneTerm_regular (T H a b : ℝ) :
    Regular ((Ioc a b).indicator (fun u => oneTerm H (T*u))) := by
  have h1 := restrict_count (a := a) (b := b) (show Continuous
    (fun u : ℝ => (T*u+H)^3) by fun_prop)
  have h2 := restrict_count (a := a) (b := b) (show Continuous
    (fun u : ℝ => (T*u)^3) by fun_prop)
  have h3 := restrict_cont (a := a) (b := b) (show Continuous
    (fun _ : ℝ => K₃*H) by fun_prop)
  convert (h1.sub h2).sub h3 using 1
  funext t
  by_cases h : t ∈ Ioc a b <;> simp [h,oneTerm]

lemma law_integrable (T H : ℝ) {a b : ℝ} {w : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hw : BoundedVariationOn w (Icc a b)) :
    IntegrableOn w (Ioc a b) ∧
    IntegrableOn (fun u => w u * u^((-1:ℝ)/2)) (Ioc a b) ∧
    IntegrableOn (fun u => w u * incr H (T*u)) (Ioc a b) ∧
    IntegrableOn (fun u => w u * (incr H (T*u))^2) (Ioc a b) ∧
    IntegrableOn (fun u => w u * (oneTerm H (T*u))^2) (Ioc a b) := by
  have hi := incr_integrable a b H (show Continuous (fun u => T*u) by fun_prop)
  have hq : ContinuousOn (fun u : ℝ => u^((-1:ℝ)/2)) (Icc a b) :=
    (continuousOn_id' _).rpow_const fun _ hu => Or.inl (ha.trans_le hu.1).ne'
  refine ⟨?_,bv_integrable hab hw (hq.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    bv_integrable hab hw hi.1,bv_integrable hab hw hi.2,bv_integrable hab hw ?_⟩
  · simpa only [mul_one] using bv_integrable hab hw
      (integrableOn_const (C := (1:ℝ)) (measure_Ioc_lt_top (μ := volume)).ne)
  · refine ((oneTerm_regular T H a b).square.on_Ioc a b).congr_fun ?_ measurableSet_Ioc
    exact fun t ht => congrArg (fun z : ℝ => z^2) (indicator_of_mem ht _)

variable {α : Type} {l : Filter α} {T H : α → ℝ} {ε v a b : ℝ} {w : ℝ → ℝ}

theorem joint_law (hm : AllMoments) (ha : 0 < a) (hab : a < b)
    (hw : BoundedVariationOn w (Icc a b)) (hε : 0 < ε)
    (ht : Tendsto T l atTop) (hh : Tendsto H l atTop)
    (hr : ∀ᶠ i in l, H i ≤ (T i)^((7:ℝ)/16-ε)) :
    Tendsto (fun i => (∫ u in Ioc a b, w u * incr (H i) (T i*u)) / (H i)^((3:ℝ)/8))
      l (𝓝 0) ∧
    Tendsto (fun i => (∫ u in Ioc a b, w u * (incr (H i) (T i*u))^2) / (H i)^((3:ℝ)/4))
      l (𝓝 (V₃ * ∫ u in Ioc a b, w u)) := by
  constructor
  · refine (weighted_mean hm ha hab hε ht hh hr w hw).congr (fun i => ?_)
    simp only [draw,← mul_div_assoc,integral_div]
  · refine (weighted_variance hm ha hab hε ht hh hr w hw).congr' ?_
    filter_upwards [hh.eventually (eventually_gt_atTop 0)] with i hi
    simp only [draw,div_pow,root_square hi,← mul_div_assoc,integral_div]

theorem critical_law (hm : AllMoments) (ha : 0 < a) (hab : a < b)
    (hw : BoundedVariationOn w (Icc a b)) (hv : 0 ≤ v)
    (ht : Tendsto T l atTop) (hh : Tendsto H l atTop)
    (hr : Tendsto (fun i => H i / (T i)^((2:ℝ)/5)) l (𝓝 v)) :
    Tendsto (fun i => (∫ u in Ioc a b, w u * (oneTerm (H i) (T i*u))^2) / (H i)^((3:ℝ)/4))
      l (𝓝 (V₃ * (∫ u in Ioc a b, w u) +
        9/16*C₄^2*v^((5:ℝ)/4) * ∫ u in Ioc a b, w u * u^((-1:ℝ)/2))) := by
  have hs := drift_range ht hr
  have hε : (0:ℝ) < 1/100 := by norm_num
  refine (shift_limit (f := fun i => draw (T i) (H i)) ha hab hv ht hh hr
    (fun _ => draw_int ..) (weighted_mean hm ha hab hε ht hh hs)
    (weighted_variance hm ha hab hε ht hh hs) hw).congr' ?_
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with i hi
  simp only [shift_eq,div_pow,root_square hi,← mul_div_assoc,integral_div]

end Chan.Cubic
