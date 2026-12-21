import CubicMain

/-! Perturbing both moments on initial intervals of the sampling block. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic
open SmallWindow

private lemma scalar_square {M : ℝ} (hm : 0 < M) (x y : ℝ) :
    |x^2 - y^2| ≤ (1/M)*y^2 + (1+M)*(x-y)^2 := by
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm]
  have he : M * (1 / M * y^2 + (1+M) * (x-y)^2) =
      y^2 + M*(1+M)*(x-y)^2 := by field_simp
  rw [he]
  exact abs_le.mpr ⟨by linarith only [sq_nonneg (y+M*(x-y)),mul_nonneg hm.le (sq_nonneg (x-y))],
    by linarith only [sq_nonneg (y-M*(x-y))]⟩

private lemma scalar_linear {M Y : ℝ} (hm : 0 < M) (hy : 0 < Y) (x : ℝ) :
    |x| ≤ Y/M + (M/Y)*x^2 := by
  apply (mul_le_mul_iff_right₀ (mul_pos hm hy)).mp
  rw [show M*Y*(Y/M+M/Y*x^2) = Y^2 + M^2*x^2 by field_simp]
  rw [← abs_of_pos (mul_pos hm hy),← abs_mul]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (Y+M*x),sq_nonneg Y,sq_nonneg (M*x)],
    by nlinarith [sq_nonneg (Y-M*x),sq_nonneg Y,sq_nonneg (M*x)]⟩

theorem compare_second {T L M A B Y : ℝ} {f g : ℝ → ℝ} (ht : 0 < T)
    (hf : Regular f) (hg : Regular g) (hm : 1 ≤ M) (hb : 0 < B) (hy : 0 < Y)
    (he : mean T L (fun t => (f t-g t)^2) ≤ B*Y/M^2)
    (hu : mean T L (fun t => g t^2) ≤ A*Y) :
    |mean T L (fun t => f t^2) - mean T L (fun t => g t^2)| ≤
      (A+2*B)*Y/M := by
  have hp := zero_lt_one.trans_le hm
  have h1 := (hg.square.scale (1/M)).on_Ioc T L
  have h2 := ((hf.sub hg).square.scale (1+M)).on_Ioc T L
  rw [← mean_sub (hf.square.on_Ioc ..) (hg.square.on_Ioc ..)]
  refine (mean_bound ht (h1.add h2) (fun t => scalar_square hp (f t) (g t))).trans ?_
  change mean T L (fun t => 1/M * g t^2 + (1+M)*(f t-g t)^2) ≤ _
  rw [mean_add h1 h2,mean_scale,mean_scale]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1/M))
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+M))).trans ?_
  calc
    _ ≤ 1/M*(A*Y) + 2*M*(B*Y/M^2) := by gcongr; linarith
    _ = _ := by field_simp

theorem compare_first {T L M B Y : ℝ} {f g : ℝ → ℝ} (ht : 0 < T)
    (hl : T ≤ L) (hu : L ≤ 2*T) (hf : Regular f) (hg : Regular g)
    (hm : 1 ≤ M) (hy : 0 < Y)
    (he : mean T L (fun t => (f t-g t)^2) ≤ B*Y^2/M^2) :
    |mean T L f - mean T L g| ≤ (1+B)*Y/M := by
  have hp := zero_lt_one.trans_le hm
  have h1 := (Regular.const (Y/M)).on_Ioc T L
  have h2 := ((hf.sub hg).square.scale (M/Y)).on_Ioc T L
  rw [← mean_sub (hf.on_Ioc ..) (hg.on_Ioc ..)]
  refine (mean_bound ht (h1.add h2) (fun t => scalar_linear hp hy (f t - g t))).trans ?_
  change mean T L (fun t => Y/M + M/Y*(f t-g t)^2) ≤ _
  rw [mean_add h1 h2,mean_const hl,mean_scale]
  refine (add_le_add (mul_le_of_le_one_left (by positivity) (length_le ht hu))
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ M/Y))).trans_eq ?_
  field_simp

end Chan.Cubic
