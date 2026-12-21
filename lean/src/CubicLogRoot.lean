import CubicRadical

/-!
# The action at a logarithmic stationary point

With m = hk and z = √m / (2 √t), the action plus m/2 is 2t times
log(z + √(1 + z²)) + z √(1 + z²). The derivative of the error in the
cubic approximation to this last expression is an exact square.
-/

noncomputable section
namespace Chan.Cubic

private def rootShape (z : ℝ) :=
  Real.log (z + Real.sqrt (1 + z ^ 2)) + z * Real.sqrt (1 + z ^ 2)

private def rootError (z : ℝ) := 2 * z + z ^ 3 / 3 - rootShape z

private lemma root_shape_deriv (z : ℝ) :
    HasDerivAt rootShape (2 * Real.sqrt (1 + z ^ 2)) z := by
  let s := Real.sqrt (1 + z ^ 2)
  have hs : 0 < s := by unfold s; positivity
  have hs2 : s ^ 2 = 1 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hz : 0 < z + s := by
    rw [← neg_lt_iff_pos_add']
    exact Real.lt_sqrt_of_sq_lt (by simp)
  have hd : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) (z / s) z := by
    convert ((hasDerivAt_pow 2 z).const_add 1).sqrt (by positivity) using 1
    unfold s
    norm_num
    ring
  have hl : HasDerivAt (fun x : ℝ => Real.log (x + Real.sqrt (1 + x ^ 2))) (1 / s) z := by
    convert ((hasDerivAt_id' z).fun_add hd).log hz.ne' using 1
    change 1 / s = (1 + z / s) / (z + s)
    field_simp
    ring
  unfold rootShape
  convert hl.fun_add ((hasDerivAt_id' z).fun_mul hd) using 1
  change 2 * s = 1 / s + (1 * s + z * (z / s))
  field_simp
  linarith only [hs2]

private lemma root_error_deriv (z : ℝ) :
    HasDerivAt rootError ((Real.sqrt (1 + z ^ 2) - 1) ^ 2) z := by
  unfold rootError
  convert ((hasDerivAt_const_mul 2).fun_add ((hasDerivAt_pow 3 z).div_const 3)).fun_sub
    (root_shape_deriv z) using 1
  norm_num
  nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 1 + z ^ 2)]

private lemma root_error_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ rootError z ∧ rootError z ≤ z ^ 5 / 20 := by
  have he : rootError 0 = 0 := by simp [rootError, rootShape]
  have hm : Monotone rootError :=
    monotone_of_hasDerivAt_nonneg root_error_deriv (fun x => sq_nonneg _)
  have hu : Monotone (fun x => x ^ 5 / 20 - rootError x) := by
    refine monotone_of_hasDerivAt_nonneg
      (f' := fun x => (x ^ 2 / 2) ^ 2 - (Real.sqrt (1 + x ^ 2) - 1) ^ 2) ?_ ?_
    · intro x
      convert ((hasDerivAt_pow 5 x).div_const 20).fun_sub (root_error_deriv x) using 1
      norm_num
      ring
    · intro x
      have h1 : 1 ≤ Real.sqrt (1 + x ^ 2) :=
        Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
      have h2 : Real.sqrt (1 + x ^ 2) - 1 ≤ x ^ 2 / 2 := by
        nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2),
          sq_nonneg (Real.sqrt (1 + x ^ 2) - 1)]
      exact sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr h1) h2 2)
  have h := hu hz
  norm_num [he] at h
  exact ⟨he ▸ hm hz, h⟩

private lemma root_exact {t h k x z : ℝ} (ht : 0 < t) (hh : 0 < h) (hk : 0 < k)
    (hx : 0 < x) (he : t * h / (x * (x + h)) = k)
    (hz : 0 < z) (hz2 : 4 * t * z ^ 2 = h * k) :
    t * Real.log (1 + h / x) + k * x = 2 * t * rootShape z - h * k / 2 := by
  let s := Real.sqrt (1 + z ^ 2)
  have hs : 0 < s := by unfold s; positivity
  have hs2 : s ^ 2 = 1 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hstat := (div_eq_iff (by positivity : x * (x + h) ≠ 0)).mp he
  have hprod : 2 * t * z * s = k * x + h * k / 2 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = t * (4 * t * z ^ 2) * s ^ 2 := by ring
      _ = t * (h * k) * (1 + z ^ 2) := by rw [hz2, hs2]
      _ = t * h * k + h * k * (4 * t * z ^ 2) / 4 := by ring
      _ = _ := by rw [hz2, hstat]; ring
  have hlog : 1 + h / x = (z + s) ^ 2 := by
    have hratio : t * (h / x) = k * (x + h) := by
      rw [← mul_div_assoc, hstat]
      field_simp
    apply mul_left_cancel₀ ht.ne'
    rw [mul_add, mul_one, hratio]
    linarith only [hprod, hz2, congrArg (fun v => t * v) hs2]
  rw [hlog, Real.log_pow]
  change t * ((↑(2 : ℕ) : ℝ) * Real.log (z + s)) + k * x =
    2 * t * (Real.log (z + s) + z * s) - h * k / 2
  push_cast
  linarith only [hprod]

/-- The two-term action with the uniform fifth-order error in (10). -/
theorem root_action {t h k x : ℝ} (ht : 0 < t) (hh : 0 < h) (hk : 0 < k)
    (hx : 0 < x) (he : t*h/(x*(x+h)) = k) :
    |t * Real.log (1+h/x) + k*x -
       (2 * Real.sqrt t * Real.sqrt (h*k) - (h*k)/2 +
        ((h*k)*Real.sqrt (h*k))/(12*Real.sqrt t))| ≤
      (h*k)^2 * Real.sqrt (h*k) / (320 * t * Real.sqrt t) := by
  let z := Real.sqrt (h * k) / (2 * Real.sqrt t)
  have hz : 0 < z := by unfold z; positivity
  have hz1 : 2 * Real.sqrt t * z = Real.sqrt (h * k) := mul_div_cancel₀ _ (by positivity)
  have hz2 : 4 * t * z ^ 2 = h * k := by
    unfold z
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (mul_pos hh hk).le]
    field_simp
    norm_num
  have hmain : 2 * t * (2 * z + z ^ 3 / 3) =
      2 * Real.sqrt t * Real.sqrt (h * k) + h * k * Real.sqrt (h * k) / (12 * Real.sqrt t) := by
    rw [← hz1, ← hz2]
    calc
      _ = 2 * (Real.sqrt t * Real.sqrt t) * (2 * z) + 2 * t * (z ^ 3 / 3) := by
        rw [Real.mul_self_sqrt ht.le]
        ring
      _ = _ := by field_simp; ring
  have hcost : 2 * t * (z ^ 5 / 20) =
      (h * k) ^ 2 * Real.sqrt (h * k) / (320 * t * Real.sqrt t) := by
    rw [← hz1, ← hz2]
    field_simp
    ring
  obtain ⟨hl, hu⟩ := root_error_bounds hz.le
  rw [root_exact ht hh hk hx he hz hz2, ← hcost]
  apply abs_le.mpr
  unfold rootError at hl hu
  constructor <;> linarith only [hmain, mul_nonneg ht.le hl, mul_le_mul_of_nonneg_left hu ht.le,
    show 0 ≤ 2 * t * (z ^ 5 / 20) by positivity]

/-- The exact positive curvature of the phase at the same stationary point. -/
theorem root_curvature {t h k x : ℝ} (ht : 0 < t) (hh : 0 < h) (hk : 0 < k)
    (hx : 0 < x) (he : t*h/(x*(x+h)) = k) :
    t*h/(x*(x+h)) * (1/x+1/(x+h)) =
      (2*k*Real.sqrt k/Real.sqrt (t*h)) * Real.sqrt (1+(h*k)/(4*t)) := by
  rw [he]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hk.le,
    Real.sq_sqrt (mul_pos ht hh).le, Real.sq_sqrt (by positivity), ← he]
  field_simp
  ring

end Chan.Cubic
