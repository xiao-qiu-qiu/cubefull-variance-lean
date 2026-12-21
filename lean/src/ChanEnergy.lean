import ChanDefs
import Mathlib.MeasureTheory.Integral.Prod

/-! Quadratic estimates for the normalized root-coordinate measure. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section

open Finset MeasureTheory
open scoped Topology
namespace Chan

def Regular (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ t, |f t| ≤ C

namespace Regular

variable {f g : ℝ → ℝ}

lemma const (a : ℝ) : Regular (fun _ => a) :=
  ⟨measurable_const, |a|, fun _ => le_rfl⟩

lemma add (hf : Regular f) (hg : Regular g) : Regular (fun t => f t + g t) := by
  obtain ⟨C,hC⟩ := hf.2
  obtain ⟨B,hB⟩ := hg.2
  exact ⟨hf.1.add hg.1, C+B, fun t => (abs_add_le _ _).trans (add_le_add (hC t) (hB t))⟩

lemma sub (hf : Regular f) (hg : Regular g) : Regular (fun t => f t - g t) := by
  obtain ⟨C,hC⟩ := hf.2
  obtain ⟨B,hB⟩ := hg.2
  exact ⟨hf.1.sub hg.1, C+B, fun t => (abs_sub _ _).trans (add_le_add (hC t) (hB t))⟩

lemma scale (a : ℝ) (hf : Regular f) : Regular (fun t => a * f t) := by
  obtain ⟨C,hC⟩ := hf.2
  refine ⟨measurable_const.mul hf.1, |a| * C, fun t => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC t) (abs_nonneg _)

lemma square (hf : Regular f) : Regular (fun t => f t ^ 2) := by
  obtain ⟨C,hC⟩ := hf.2
  refine ⟨hf.1.pow_const _, C^2, fun t => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC t) _

lemma sum {ι : Type} (s : Finset ι) {u : ι → ℝ → ℝ} (h : ∀ i ∈ s, Regular (u i)) :
    Regular (fun t => ∑ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma wt {T : ℝ} (hT : 0 < T) (hf : Regular f) :
    IntegrableOn (fun t => 2 * t * f t) (Set.Ioc T (T * Real.sqrt 2)) := by
  obtain ⟨C,hC⟩ := hf.2
  have h := hf.1
  refine (integrableOn_const (C := 2 * (T * Real.sqrt 2) * C)
    (measure_Ioc_lt_top (μ := volume)).ne).mono'
      (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (hT.le.trans ht.1.le))]
  exact mul_le_mul (by gcongr; exact ht.2) (hC t) (abs_nonneg _) (by positivity)

end Regular

def avg (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in Set.Ioc T (T * Real.sqrt 2), 2 * t * f t) / T^2

section
variable {T : ℝ} {f g : ℝ → ℝ}

lemma avg_scale (T a : ℝ) (f : ℝ → ℝ) :
    avg T (fun t => a * f t) = a * avg T f := by
  simp only [avg, mul_left_comm (2 * _) a, integral_const_mul, mul_div_assoc]

lemma avg_add (hT : 0 < T) (hf : Regular f) (hg : Regular g) :
    avg T (fun t => f t + g t) = avg T f + avg T g := by
  simp only [avg,mul_add,integral_add (hf.wt hT) (hg.wt hT),add_div]

lemma avg_sub (hT : 0 < T) (hf : Regular f) (hg : Regular g) :
    avg T (fun t => f t - g t) = avg T f - avg T g := by
  simp only [avg,mul_sub,integral_sub (hf.wt hT) (hg.wt hT),sub_div]

lemma avg_mono (hT : 0 < T) (hf : Regular f) (hg : Regular g)
    (h : ∀ t ∈ Set.Ioc T (T * Real.sqrt 2), f t ≤ g t) : avg T f ≤ avg T g := by
  exact div_le_div_of_nonneg_right (setIntegral_mono_on (hf.wt hT) (hg.wt hT)
    measurableSet_Ioc (fun t ht => mul_le_mul_of_nonneg_left (h t ht)
      (mul_nonneg (by norm_num) (hT.le.trans ht.1.le)))) (sq_nonneg _)

lemma avg_sum {ι : Type} (hT : 0 < T) (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Regular (f i)) :
    avg T (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, avg T (f i) := by
  simp only [avg,mul_sum,integral_finsetSum _ (fun i hi => (hf i hi).wt hT),sum_div]

lemma energy_nonneg (hT : 0 < T) (f : ℝ → ℝ) : 0 ≤ energy T f := by
  refine div_nonneg (setIntegral_nonneg measurableSet_Ioc fun x h => ?_) (sq_nonneg _)
  exact mul_nonneg (mul_nonneg (by norm_num) (hT.le.trans h.1.le)) (sq_nonneg _)

lemma energy_le_of_bound (hT : 0 < T) (hf : Regular f) {A : ℝ}
    (h : ∀ t ∈ Set.Ioc T (T * Real.sqrt 2), |f t| ≤ A) :
    energy T f ≤ 4 * A^2 := by
  rw [energy,div_le_iff₀ (by positivity)]
  have ht : T * Real.sqrt 2 ≤ 2*T := by
    rw [mul_comm]
    gcongr
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hr : T ≤ T * Real.sqrt 2 := le_mul_of_one_le_right hT.le (by
    exact Real.one_le_sqrt.mpr (by norm_num))
  refine (setIntegral_mono_on (hf.square.wt hT)
    (integrableOn_const (C := 4*T*A^2) (measure_Ioc_lt_top ..).ne)
      measurableSet_Ioc ?_).trans ?_
  · intro t hmem
    have ha : (f t)^2 ≤ A^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h t hmem) _
    exact mul_le_mul (by linarith only [hmem.2, ht]) ha (sq_nonneg _) (by positivity)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hr]
  have hb : T * Real.sqrt 2 - T ≤ T := by linarith
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 4*T*A^2)).trans_eq (by ring)

lemma energy_sum {ι : Type} (hT : 0 < T) (s : Finset ι) (w : ι → ℝ)
    {u : ι → ℝ → ℝ} (hu : ∀ i ∈ s, Regular (u i)) (hw : ∀ i ∈ s, 0 < w i) :
    energy T (fun t => ∑ i ∈ s, u i t) ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, (w i)⁻¹ * energy T (u i) := by
  let v (i : ι) (t : ℝ) := (w i)⁻¹ * (u i t)^2
  have hv : ∀ i ∈ s, Regular (v i) := fun i hi => (hu i hi).square.scale _
  have hs := (Regular.sum s hu).square
  have h := avg_mono hT hs ((Regular.sum s hv).scale (∑ i ∈ s, w i))
  refine (h fun t _ => ?_).trans_eq ?_
  · apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i hi => (hw i hi).le
    · exact fun i hi => mul_nonneg (inv_nonneg.mpr (hw i hi).le) (sq_nonneg _)
    · intro i hi
      unfold v
      rw [mul_inv_cancel_left₀ (hw i hi).ne']
  rw [avg_scale, avg_sum hT s hv]
  simp only [v,avg_scale]
  rfl

lemma energy_scale (T a : ℝ) (f : ℝ → ℝ) :
    energy T (fun t => a * f t) = a^2 * energy T f := by
  unfold energy
  simp only [mul_pow]
  exact avg_scale T (a^2) (fun t => f t ^ 2)

lemma energy_perturb (hT : 0 < T) (hf : Regular f) (hg : Regular g) {δ : ℝ}
    (hd : 0 < δ) :
    |energy T (fun t => f t + g t) - energy T f| ≤
      δ * energy T f + (1 + 1/δ) * energy T g := by
  let v (t : ℝ) := (f t + g t)^2 - f t^2
  let w (t : ℝ) := δ * f t^2 + (1 + 1/δ) * g t^2
  have hv : Regular v := (hf.add hg).square.sub hf.square
  have hw : Regular w := (hf.square.scale _).add (hg.square.scale _)
  have h (t : ℝ) : |v t| ≤ w t := by
    unfold v w
    rw [abs_le]
    constructor
    · field_simp
      linarith only [sq_nonneg (δ*f t + g t), mul_nonneg hd.le (sq_nonneg (g t))]
    · field_simp
      linarith only [sq_nonneg (δ*f t - g t)]
  have bound : |avg T v| ≤ avg T w := by
    rw [abs_le]
    constructor
    · have lo := avg_mono hT (hw.scale (-1)) hv (fun t _ => by
        simpa using (abs_le.mp (h t)).1)
      rw [avg_scale, neg_one_mul] at lo
      exact lo
    · exact avg_mono hT hv hw fun t _ => (abs_le.mp (h t)).2
  unfold v w at bound
  rw [avg_sub hT (hf.add hg).square hf.square, avg_add hT (hf.square.scale _)
    (hg.square.scale _), avg_scale, avg_scale] at bound
  exact bound

end
end Chan
