import ChanArithmetic
import ChanEnergy
import Mathlib.MeasureTheory.Function.Floor

/-!
# Removing the continuous part of a box

Dilation identifies the two integrals up to a change of length at the
two endpoints. Only boundedness of the sawtooth enters this step.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section

open MeasureTheory Finset
namespace Chan

lemma saw_meas : Measurable saw := by
  unfold saw
  fun_prop

lemma saw_bound (x : ℝ) : |saw x| ≤ 1 := by
  rw [abs_le,saw]
  constructor <;> linarith only [Int.floor_le x, Int.lt_floor_add_one x]

lemma df_bound (H b t : ℝ) : |df H b t| ≤ 2 := by
  unfold df
  exact (abs_sub ..).trans ((add_le_add (saw_bound _) (saw_bound _)).trans (by norm_num))

lemma reg_df (H b : ℝ) : Regular (df H b) := by
  refine ⟨?_,2,df_bound H b⟩
  exact (saw_meas.comp (by fun_prop : Measurable fun t => (t + H) / p32 b)).sub
    (saw_meas.comp (by fun_prop : Measurable fun t : ℝ => t / p32 b))

lemma reg_small (R : ℝ) : Regular (small R) := by
  exact Regular.sum (sf ⌊R^41⌋₊) (u := fun b => df (R^60) b) fun b _ => reg_df _ b

lemma Regular.on_Ioc {g : ℝ → ℝ} (hg : Regular g) (a b : ℝ) :
    IntegrableOn g (Set.Ioc a b) := by
  obtain ⟨C,hC⟩ := hg.2
  refine (integrableOn_const (C := C) (measure_Ioc_lt_top (μ := volume)).ne).mono'
    hg.1.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  exact (Real.norm_eq_abs _).le.trans (hC t)

lemma Regular.interval {g : ℝ → ℝ} (hg : Regular g) (a b : ℝ) :
    IntervalIntegrable g volume a b :=
  ⟨hg.on_Ioc a b,hg.on_Ioc b a⟩

def fill (H L W t : ℝ) := ∫ u in Set.Ioc L (2*L), df H (W*u) t

def diffBox (H L W t : ℝ) := D L (2*L) (fun u => df H (W*u) t)

private lemma fill_meas (H W : ℝ) :
    Measurable (fun p : ℝ × ℝ => df H (W * p.2) p.1) := by
  unfold df p32
  exact (saw_meas.comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
    (p.1+H) / ((W*p.2)^((3:ℝ)/2)))).sub
      (saw_meas.comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
        p.1 / ((W*p.2)^((3:ℝ)/2))))

lemma reg_fill (H L W : ℝ) : Regular (fill H L W) := by
  constructor
  · exact ((fill_meas H W).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc L (2*L)))).measurable
  · refine ⟨2 * volume.real (Set.Ioc L (2*L)),fun t => ?_⟩
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top ..)
      (fun u _ => (Real.norm_eq_abs _).le.trans (df_bound H (W*u) t))

lemma reg_box (H L W : ℝ) : Regular (diffBox H L W) :=
  (Regular.sum (Ioc ⌊L⌋₊ ⌊2*L⌋₊) (u := fun n => df H (W*n))
    fun _ _ => reg_df _ _).sub (reg_fill H L W)

private lemma short_change (g : ℝ → ℝ) (hg : ∀ x, |g x| ≤ 1) {r u : ℝ}
    (hu : 0 ≤ u) (hr : r ≤ 1) :
    |∫ x in r*u..u, g x| ≤ (1-r)*u := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := r*u) (b := u) (f := g) (C := 1) fun t _ => by simpa only [Real.norm_eq_abs] using hg t
  have hn : 0 ≤ u-r*u := sub_nonneg.mpr (mul_le_of_le_one_left hu hr)
  rw [Real.norm_eq_abs,abs_of_nonneg hn] at h
  linarith

private lemma dilation_change (g : ℝ → ℝ) (hgm : Measurable g) (hg : ∀ x, |g x| ≤ 1)
    {L r : ℝ} (hL : 0 < L) (hr' : r ≤ 1) :
    |∫ u in Set.Ioc L (2*L), (g (r*u) - g u)| ≤ 4*(1-r)*L := by
  have reg : Regular g := ⟨hgm,1,hg⟩
  have rreg : Regular (fun u => g (r*u)) := ⟨hgm.comp (by fun_prop),1,fun _ => hg _⟩
  have eq := intervalIntegral.smul_integral_comp_mul_left (a := L) (b := 2*L) g r
  rw [smul_eq_mul] at eq
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (reg.interval (r*L) L) (reg.interval L (2*L))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (reg.interval (r*L) (r*(2*L))) (reg.interval (r*(2*L)) (2*L))
  have h₃ := short_change g hg hL.le hr'
  have h₄ := short_change g hg (show 0 ≤ 2*L by positivity) hr'
  have h₅ := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := L) (b := 2*L) (f := fun u => g (r*u)) (C := 1) fun t _ =>
      (Real.norm_eq_abs _).le.trans (hg _)
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 2*L-L)] at h₅
  have hp : |(1-r) * ∫ u in L..2*L, g (r*u)| ≤ (1-r)*L := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hr')]
    exact mul_le_mul_of_nonneg_left (h₅.trans (by linarith)) (sub_nonneg.mpr hr')
  rw [← intervalIntegral.integral_of_le (by linarith : L ≤ 2*L),
    intervalIntegral.integral_sub (rreg.interval ..) (reg.interval ..)]
  rw [abs_le] at h₃ h₄ hp ⊢
  constructor <;> linarith only [h₃,h₄,h₁,h₂,eq,hp]

set_option maxHeartbeats 600000 in
theorem fill_bound {T H L W t : ℝ} (hT : 0 < T) (hH : 0 < H) (hL : 0 < L)
    (hW : 0 < W) (ht : T ≤ t) : |fill H L W t| ≤ 4 * (H/T) * L := by
  let z := t/(t+H)
  let r := z ^ ((2:ℝ)/3)
  have ht' := hT.trans_le ht
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1 := (div_le_one (by positivity : 0 < t+H)).mpr (by linarith)
  have hr : 0 < r := Real.rpow_pos_of_pos hz _
  have hr' : r ≤ 1 := Real.rpow_le_one hz.le hz' (by norm_num)
  have he : p32 r = z := by
    rw [p32, ← Real.rpow_mul hz.le]
    norm_num
  have hl : z ≤ r := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hz'
      (by norm_num : (2:ℝ)/3 ≤ 1)
  have hs : 1-r ≤ H/T := by
    refine (sub_le_sub_left hl 1).trans ?_
    unfold z
    rw [show 1 - t/(t+H) = H/(t+H) by field_simp; ring]
    exact div_le_div_of_nonneg_left hH.le hT (by linarith)
  let g (u : ℝ) := saw (t/p32 (W*u))
  have hgm : Measurable g := by
    apply saw_meas.comp
    unfold p32
    fun_prop
  have hdiff : fill H L W t = ∫ u in Set.Ioc L (2*L), (g (r*u) - g u) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hu' := hL.trans hu.1
    change saw ((t+H) / p32 (W*u)) - saw (t/p32 (W*u)) =
      saw (t/p32 (W*(r*u))) - saw (t/p32 (W*u))
    refine congrArg (fun x : ℝ => saw x - saw (t/p32 (W*u))) ?_
    rw [mul_left_comm W r u, show p32 (r*(W*u)) = p32 r * p32 (W*u) from
      Real.mul_rpow hr.le (by positivity), he]
    have hv : t/z = t+H := by unfold z; field_simp
    rw [← div_div, hv]
  rw [hdiff]
  exact (dilation_change g hgm (fun _ => saw_bound _) hL hr').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hL.le)

end Chan
