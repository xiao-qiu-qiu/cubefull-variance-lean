import CubicDefs
import TransKLKernel
import ChanBlockRatio

/-! Finite log sums and Fourier transforms of short real functions. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Chan.Cubic
open Transition Block

/-- Real endpoints always mean a left-open, right-closed interval. -/
def lattice (a b : ℝ) : Finset ℕ := Finset.Ioc ⌊a⌋₊ ⌊b⌋₊

def dir (ξ r a b : ℝ) : ℂ := ∑ n ∈ lattice a b, exponential (ξ * r * Real.log n)

def remSum (ξ r a b : ℝ) : ℂ :=
  dir ξ r a b - ∫ x in Ioc a b, exponential (ξ * r * Real.log x)

/-- The normalization for lattice discrepancies also covers subunit intervals. -/
def mass (L : ℝ) : ℝ := min L (Real.sqrt L)

def trans (r : ℝ) (f : ℝ → ℝ) : ℂ := ∫ x, (f x : ℂ) * exponential (r * x)

def symb (A : Axis) (r : ℝ) : ℂ :=
  (∑ n ∈ lattice A.lo A.hi, exponential (r * A.loc n)) -
    ∫ u in Ioc A.lo A.hi, exponential (r * A.loc u)

def atoms (A : Axis) (r : ℝ) : ℂ :=
  ∑ n ∈ lattice A.lo A.hi, exponential (r * A.loc n)

lemma exp_norm (x : ℝ) : ‖exponential x‖ = 1 :=
  KusminLandau.norm_exponential x

lemma exp_add (x y : ℝ) : exponential (x+y) = exponential x * exponential y := by
  unfold exponential
  rw [← Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

lemma exp_neg (x : ℝ) : exponential (-x) = conj (exponential x) := by
  rw [← Complex.inv_eq_conj (exp_norm x),exponential,exponential,← Complex.exp_neg]
  push_cast
  congr 1
  ring

lemma exp_meas : Measurable exponential := by unfold exponential; fun_prop

lemma trans_neg (r : ℝ) (f : ℝ → ℝ) : trans (-r) f = conj (trans r f) := by
  simp only [trans,neg_mul,exp_neg,← integral_conj,map_mul,Complex.conj_ofReal]

lemma trans_int {f : ℝ → ℝ} (hi : Integrable f) (r : ℝ) :
    Integrable (fun x => (f x : ℂ)*exponential (r*x)) := by
  exact hi.ofReal.mul_bdd
    (exp_meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => (exp_norm _).le))

lemma trans_shift (r y : ℝ) (f : ℝ → ℝ) :
    trans r (fun x => f (x + -y)) = trans r f * exponential (r*y) := by
  unfold trans
  rw [← integral_add_right_eq_self (fun x => (f (x + -y) : ℂ) * exponential (r*x)) y]
  simp only [add_neg_cancel_right,mul_add,exp_add,← mul_assoc,integral_mul_const]

lemma symb_log (a b j c r : ℝ) :
    symb (logAxis a b j c) (r/256) =
      remSum (j/256) r a b * exponential (r/256*c) := by
  have he (u : ℝ) : exponential (r / 256 * (j * Real.log u + c)) =
      exponential (j/256*r*Real.log u) * exponential (r/256*c) := by
    rw [← exp_add]
    congr 1
    ring
  simp only [symb,logAxis,remSum,dir,he,integral_mul_const,← Finset.sum_mul,sub_mul]

lemma atoms_log (a b j c r : ℝ) :
    atoms (logAxis a b j c) (r/256) =
      dir (j/256) r a b * exponential (r/256*c) := by
  simp only [atoms,logAxis,dir,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [← exp_add]
  congr 1
  ring

lemma trans_op (A : Axis) {f : ℝ → ℝ} (hf : Test f) (hi : Integrable f) (r : ℝ) :
    trans r (A.rev.op f) = trans r f * symb A r := by
  let μ := volume.restrict (Ioc A.lo A.hi)
  let h (u x : ℝ) := (f (x + -A.loc u) : ℂ) * exponential (r*x)
  have hp : Integrable (Function.uncurry h) (μ.prod volume) := by
    refine (A.rev.shifted_integrable hf hi).ofReal.mul_bdd (c := 1)
      (exp_meas.comp (measurable_const.mul measurable_snd)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun _ => (exp_norm _).le)
  have hk (u : ℝ) : Integrable (h u) := trans_int (hi.comp_add_right _) _
  have he (u : ℝ) : (∫ x, h u x) = trans r f * exponential (r*A.loc u) :=
    trans_shift r _ f
  calc
    _ = ∫ x, (∑ n ∈ lattice A.lo A.hi, h n x) - ∫ u, h u x ∂μ := by
      simp only [trans,Axis.op,Axis.rev,D,lattice,h,μ,Complex.ofReal_sub,
        Complex.ofReal_sum,integral_complex_ofReal,sub_mul,Finset.sum_mul,integral_mul_const]
    _ = (∑ n ∈ lattice A.lo A.hi, ∫ x, h n x) - ∫ u, (∫ x, h u x) ∂μ := by
      have hi' : ∀ n ∈ lattice A.lo A.hi, Integrable (h n) := fun n _ => hk n
      have hi'' : Integrable (fun x => ∫ u, h u x ∂μ) := hp.integral_prod_right
      rw [integral_sub (integrable_finsetSum _ hi') hi'']
      exact congrArg₂ (· - ·) (integral_finsetSum _ hi') (integral_integral_swap hp).symm
    _ = _ := by
      simp_rw [he]
      rw [integral_const_mul,← Finset.mul_sum,← mul_sub]
      rfl

end Chan.Cubic
