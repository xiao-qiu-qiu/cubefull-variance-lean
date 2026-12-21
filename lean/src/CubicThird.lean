import CubicLogSum

/-! An uncentered third axis acts by a finite sum of translations. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic
open Transition Block

def discrete (A : Axis) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ lattice A.lo A.hi, f (x + -A.loc n)

theorem discrete_test (A : Axis) {f : ℝ → ℝ} (hf : Test f) : Test (discrete A f) := by
  obtain ⟨C,hC⟩ := hf.bdd
  let S := lattice A.lo A.hi
  constructor
  · exact Finset.measurable_fun_sum S
      (fun _ _ => hf.meas.comp (measurable_id.add measurable_const))
  · refine ⟨S.card • C,fun x => ?_⟩
    exact (norm_sum_le S _).trans (Finset.sum_le_card_nsmul S _ C (fun _ _ => hC _))

theorem discrete_int (A : Axis) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (discrete A f) :=
  integrable_finsetSum _ (fun _ _ => hf.comp_add_right _)

theorem discrete_trans (A : Axis) {f : ℝ → ℝ} (hf : Integrable f) (r : ℝ) :
    trans r (discrete A f) = trans r f * atoms A r := by
  let S := lattice A.lo A.hi
  have hi : ∀ n ∈ S, Integrable (fun x => (f (x + -A.loc n) : ℂ) * exponential (r*x)) :=
    fun _ _ => trans_int (hf.comp_add_right _) r
  unfold trans discrete atoms
  simp only [Complex.ofReal_sum,Finset.sum_mul]
  rw [integral_finsetSum S hi,Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => trans_shift _ _ f

def triple (A B C : Axis) (f : ℝ → ℝ) : ℝ → ℝ :=
  discrete C (A.rev.op (B.rev.op f))

variable (A B C : Axis)

lemma triple_test {f : ℝ → ℝ} (hf : Test f) : Test (triple A B C f) :=
  discrete_test _ (A.rev.test (B.rev.test hf))

lemma triple_int {f : ℝ → ℝ} (hf : Test f) (hi : Integrable f) :
    Integrable (triple A B C f) :=
  discrete_int _ (A.rev.op_int (B.rev.test hf) (B.rev.op_int hf hi))

lemma triple_diff (s x : ℝ) :
    triple A B C step (x+s) - triple A B C step x = triple A B C (window s) x := by
  unfold triple discrete
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [add_right_comm x]
  exact profile_diff A B _ _

lemma triple_transform {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    trans r (triple A B C (window s)) =
      trans r (window s) * symb B r * symb A r * atoms C r := by
  have hi := window_int hs
  have ht := window_test s
  unfold triple
  rw [discrete_trans _ (A.rev.op_int (B.rev.test ht) (B.rev.op_int ht hi)),
    trans_op _ (B.rev.test ht) (B.rev.op_int ht hi),trans_op _ ht hi]

end Chan.Cubic
