import TransExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The discrete first derivative kernel

On one strip between consecutive integers, the kernel for summation by
parts lies on a vertical line. Its variation is an endpoint difference.
-/

noncomputable section
open scoped Real
open Complex (I)

namespace Chan.Transition.KusminLandau

lemma norm_exponential (x : ℝ) : ‖exponential x‖ = 1 := by
  simpa only [exponential, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.norm_exp_ofReal_mul_I (2 * π * x)

lemma exponential_step (u v : ℝ) (k : ℤ) :
    exponential (v - u - k) * exponential u = exponential v := by
  unfold exponential
  rw [← Complex.exp_add, show
    2 * (π : ℂ) * ((v - u - k : ℝ) : ℂ) * I + 2 * (π : ℂ) * u * I =
      2 * (π : ℂ) * v * I - k * (2 * (π : ℂ) * I) by push_cast; ring,
    Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

private lemma sin_lower {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Set.Icc δ (1 - δ)) :
    2 * δ ≤ Real.sin (π * x) := by
  have left (t : ℝ) (ht : δ ≤ t) (ht' : t ≤ 1 / 2) : 2 * δ ≤ Real.sin (π * t) := by
    have h := Real.le_sin_mul (x := 2 * t) (by linarith) (by linarith)
    rw [show π / 2 * (2 * t) = π * t by ring] at h
    exact (by linarith : 2 * δ ≤ 2 * t).trans h
  rcases le_total x (1 / 2) with h | h
  · exact left x hx.1 h
  · rw [← Real.sin_pi_sub, ← mul_one_sub]
    exact left (1 - x) (by linarith [hx.2]) (by linarith)

private lemma sin_pos {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Set.Icc δ (1 - δ)) :
    0 < Real.sin (π * x) :=
  lt_of_lt_of_le (by positivity) (sin_lower hδ hx)

/-- The reciprocal of the forward difference multiplier, in half-angle form. -/
def kernel (x : ℝ) : ℂ :=
  Complex.exp (-((π * x : ℝ) : ℂ) * I) / (((2 * Real.sin (π * x) : ℝ) : ℂ) * I)

/-- The imaginary coordinate of the kernel. -/
def height (x : ℝ) : ℝ := -Real.cos (π * x) / (2 * Real.sin (π * x))

variable {δ x y : ℝ}

lemma kernel_mul_exp (hδ : 0 < δ) (hx : x ∈ Set.Icc δ (1 - δ)) :
    kernel x * exponential x = kernel x + 1 := by
  have hs : 0 < 2 * Real.sin (π * x) := mul_pos (by norm_num) (sin_pos hδ hx)
  have hd := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') Complex.I_ne_zero
  unfold kernel exponential
  rw [div_mul_eq_mul_div, ← Complex.exp_add, show
    -((π * x : ℝ) : ℂ) * I + 2 * (π : ℂ) * x * I = ((π * x : ℝ) : ℂ) * I by
      push_cast
      ring, div_add_one hd, ← Complex.cos_add_sin_I, ← Complex.cos_sub_sin_I,
    ← Complex.ofReal_sin, Complex.ofReal_mul (2 : ℝ), Complex.ofReal_ofNat]
  ring

lemma norm_kernel_le (hδ : 0 < δ) (hx : x ∈ Set.Icc δ (1 - δ)) :
    ‖kernel x‖ ≤ 1 / (4 * δ) := by
  have hs := sin_lower hδ hx
  rw [kernel, norm_div, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma kernel_eq (hδ : 0 < δ) (hx : x ∈ Set.Icc δ (1 - δ)) :
    kernel x = -(1 / 2) - (height x : ℂ) / I := by
  have hs := Complex.ofReal_ne_zero.mpr (sin_pos hδ hx).ne'
  rw [kernel, ← Complex.cos_sub_sin_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    height, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul (2 : ℝ),
    Complex.ofReal_ofNat]
  field_simp
  ring

private lemma height_mono (hδ : 0 < δ) (hx : x ∈ Set.Icc δ (1 - δ))
    (hy : y ∈ Set.Icc δ (1 - δ)) (hxy : x ≤ y) : height x ≤ height y := by
  have hp := Real.pi_pos
  have h := Real.sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hxy hp.le))
    (by nlinarith [hx.1, hy.2])
  rw [Real.sin_sub] at h
  rw [height, height, div_le_div_iff₀ (mul_pos (by norm_num) (sin_pos hδ hx))
    (mul_pos (by norm_num) (sin_pos hδ hy))]
  linarith

lemma norm_kernel_sub (hδ : 0 < δ) (hx : x ∈ Set.Icc δ (1 - δ))
    (hy : y ∈ Set.Icc δ (1 - δ)) (hxy : x ≤ y) :
    ‖kernel x - kernel y‖ = height y - height x := by
  rw [kernel_eq hδ hx, kernel_eq hδ hy, sub_sub_sub_cancel_left, ← sub_div,
    ← Complex.ofReal_sub, norm_div, Complex.norm_I, div_one, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (height_mono hδ hx hy hxy))]

end Chan.Transition.KusminLandau
