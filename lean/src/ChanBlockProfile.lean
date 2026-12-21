import ChanBlockOps

/-!
# Profiles on the logarithmic axis

A difference of the cumulative profile is the translate of a short indicator.
Its squared norm can be bounded by two autocorrelations with different scales.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
open MeasureTheory Set Filter
namespace Chan.Block

def step (x : ℝ) : ℝ := (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x

def window (s x : ℝ) : ℝ := step (x+s) - step x

def profile (A B : Axis) : ℝ → ℝ := A.rev.op (B.rev.op step)

def autoCorr (A : Axis) (s : ℝ) : ℝ → ℝ := A.op (A.rev.op (window s))

lemma step_test : Test step := by
  refine ⟨measurable_const.indicator measurableSet_Ici, 1, fun x => ?_⟩
  by_cases hx : 0 ≤ x <;> simp [step, hx]

lemma window_test (s : ℝ) : Test (window s) :=
  (step_test.comp (measurable_id.add measurable_const)).sub step_test

lemma window_eq {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) :
    window s (x + -y) = (Ioc x (x+s)).indicator (fun _ => (1 : ℝ)) y := by
  simp only [window, step, indicator_apply, mem_Ici, mem_Ioc]
  split_ifs <;> grind

lemma window_int {s : ℝ} (hs : 0 ≤ s) : Integrable (window s) := by
  have he : window s = (Ico (-s) 0).indicator (fun _ => (1 : ℝ)) := by
    funext x
    simp only [window, step, indicator_apply, mem_Ici, mem_Ico]
    split_ifs <;> grind
  rw [he, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp [Real.volume_Ico])

lemma profile_test (A B : Axis) : Test (profile A B) :=
  A.rev.test (B.rev.test step_test)

lemma profile_diff (A B : Axis) (s x : ℝ) :
    profile A B (x+s) - profile A B x = A.rev.op (B.rev.op (window s)) x := by
  unfold profile
  rw [A.rev.diff (B.rev.test step_test)]
  have he : (fun z => B.rev.op step (z+s) - B.rev.op step z) = B.rev.op (window s) :=
    funext (B.rev.diff step_test s)
  rw [he]

lemma profile_int (A B : Axis) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x => (profile A B (x+s) - profile A B x)^2) := by
  simp_rw [profile_diff]
  exact (A.rev.test (B.rev.test (window_test s))).sq_int
    (A.rev.op_int (B.rev.test (window_test s)) (B.rev.op_int (window_test s) (window_int hs)))

lemma autoCorr_test (A : Axis) (s : ℝ) : Test (autoCorr A s) :=
  A.test (A.rev.test (window_test s))

lemma autoCorr_int (A : Axis) {s : ℝ} (hs : 0 ≤ s) : Integrable (autoCorr A s) :=
  A.op_int (A.rev.test (window_test s)) (A.rev.op_int (window_test s) (window_int hs))

lemma profile_square (A B : Axis) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, (profile A B (x+s) - profile A B x)^2) =
      ∫ x, autoCorr A s x * autoCorr B s x := by
  simp_rw [profile_diff]
  exact A.mixed_square B (window_test s) (window_int hs)

/-- Weighted Cauchy inequality, with no square root or division by the energy. -/
lemma profile_le (A B : Axis) {s α β M : ℝ} (hs : 0 ≤ s) (ha : 0 < α) (hb : 0 < β)
    (hA : (∫ x, (autoCorr A s x)^2) ≤ M * α^2)
    (hB : (∫ x, (autoCorr B s x)^2) ≤ M * β^2) :
    (∫ x, (profile A B (x+s) - profile A B x)^2) ≤ M * α * β := by
  rw [profile_square A B hs]
  have h1 := (autoCorr_test A s).sq_int (autoCorr_int A hs)
  have h2 := (autoCorr_test B s).sq_int (autoCorr_int B hs)
  have h3 := (autoCorr_test B s).mul_left (autoCorr_int A hs)
  apply le_of_mul_le_mul_left _ (show 0 < 2*α*β by positivity)
  calc
    _ = ∫ x, (2*α*β) * (autoCorr A s x * autoCorr B s x) := (integral_const_mul _ _).symm
    _ ≤ ∫ x, β^2 * (autoCorr A s x)^2 + α^2 * (autoCorr B s x)^2 := by
      refine integral_mono (h3.const_mul _) ((h1.const_mul _).add (h2.const_mul _)) ?_
      intro x
      nlinarith only [sq_nonneg (β * autoCorr A s x - α * autoCorr B s x)]
    _ = β^2 * (∫ x, (autoCorr A s x)^2) + α^2 * (∫ x, (autoCorr B s x)^2) := by
      rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ β^2 * (M * α^2) + α^2 * (M * β^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
    _ = _ := by ring

end Chan.Block
