import CubicCut
import CubicRecover
import ChanContinuous

/-! Regularity on real sampling intervals. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic

lemma diff_bound (H P t : ℝ) : |diff H P t| ≤ 2 := by
  exact (abs_sub ..).trans ((add_le_add (saw_bound _) (saw_bound _)).trans (by norm_num))

lemma diff_regular (H P : ℝ) : Regular (diff H P) :=
  ⟨(saw_meas.comp ((measurable_id.add_const H).div_const P)).sub
    (saw_meas.comp (measurable_id.div_const P)),2,diff_bound H P⟩

lemma part_regular (H : ℝ) (s : Finset Base) : Regular (part H s) :=
  Regular.sum s (u := fun i => diff H (base i)) fun _ _ => diff_regular _ _

lemma integral_regular (H a b h c : ℝ) :
    Regular (fun t => ∫ x in Ioc a b, diff H (period (h*x) c) t) := by
  have hm : Measurable (fun p : ℝ × ℝ => diff H (period (h*p.2) c) p.1) := by
    unfold diff period
    exact (saw_meas.comp (by fun_prop : Measurable (fun p : ℝ × ℝ =>
      (p.1+H) / ((h*p.2)^((4:ℝ)/3) * c^((5:ℝ)/3))))).sub
        (saw_meas.comp (by fun_prop : Measurable (fun p : ℝ × ℝ =>
          p.1 / ((h*p.2)^((4:ℝ)/3) * c^((5:ℝ)/3)))))
  refine ⟨(hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc a b))).measurable,2 * volume.real (Ioc a b),fun t => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top ..)
    (fun _ _ => (Real.norm_eq_abs _).le.trans (diff_bound ..))

lemma row_regular (H B D h k : ℝ) : Regular (row H B D h k) := by
  unfold row Chan.D
  apply Regular.sum
  intro n _
  exact (Regular.sum (lattice (B/h) (2*(B/h)))
    (u := fun m => diff H (period (h*m) (k*n))) (fun _ _ => diff_regular _ _)).sub
      (integral_regular H (B/h) (2*(B/h)) h (k*n))

lemma local_regular (H B D : ℝ) : Regular (localMean H B D) := by
  unfold localMean
  apply Regular.sum
  intro n _
  simpa only [one_mul] using (integral_regular H B (2*B) 1 n).scale (wt n)

lemma residual_regular (H B D : ℝ) : Regular (residual H B D) :=
  (part_regular H _).sub (local_regular H B D)

lemma cut_regular (N : ℕ) (H : ℝ) : Regular (mainCut N H) := by
  unfold mainCut
  refine (part_regular _ _).sub (Regular.sum _ ?_)
  intro n _
  simpa only [one_mul] using (integral_regular H (1/2) N 1 n).scale (wt n)

end Chan.Cubic
