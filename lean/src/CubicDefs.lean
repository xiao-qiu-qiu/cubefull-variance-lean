import ChanDefs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Cube-full counts in a translated cube-root interval

The two free bases have exponents four and five. Their prime supports
are disjoint. All sums are over natural numbers with zero terms on the axes.
-/

noncomputable section
open MeasureTheory
namespace Chan.Cubic

abbrev Base := ℕ × ℕ

def good (b c : ℕ) : Prop := Squarefree b ∧ Squarefree c ∧ Nat.Coprime b c

instance (b c : ℕ) : Decidable (good b c) := by unfold good; infer_instance

def full (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, 3 ≤ n.factorization p

instance (n : ℕ) : Decidable (full n) := by unfold full; infer_instance

def count (x : ℝ) : ℝ := (((Finset.Icc 1 ⌊x⌋₊).filter full).card : ℝ)

def period (x y : ℝ) : ℝ := x^((4:ℝ)/3) * y^((5:ℝ)/3)

def base (i : Base) : ℝ := period i.1 i.2

def bases (N M : ℕ) : Finset Base :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 M).filter fun i => good i.1 i.2

def box (B D : ℝ) : Finset Base :=
  (Finset.Ioc ⌊B⌋₊ ⌊2*B⌋₊ ×ˢ Finset.Ioc ⌊D⌋₊ ⌊2*D⌋₊).filter fun i => good i.1 i.2

def diff (H P t : ℝ) : ℝ := saw ((t+H)/P) - saw (t/P)

def part (H : ℝ) (s : Finset Base) (t : ℝ) : ℝ :=
  ∑ i ∈ s, diff H (base i) t

def dens (c : ℕ) : ℝ := 1 / zeta 2 * ∏ p ∈ c.primeFactors, (p:ℝ) / (p+1:ℝ)

def wt (c : ℕ) : ℝ := if Squarefree c then dens c else 0

def K₃ : ℝ := ∑' i : Base, if good i.1 i.2 then 1 / base i else 0

def A₃ : ℝ := ∑' c : ℕ, wt c / (c:ℝ)^((5:ℝ)/4)

def C₄ : ℝ := (riemannZeta ((3:ℂ)/4)).re * A₃

def V₃ : ℝ := A₃ * ∫ v in Set.Ioi (0:ℝ), F (v^((-4:ℝ)/3))

def diag (H : ℝ) : ℝ := ∑' i : Base, if good i.1 i.2 then F (H / base i) else 0

def centered (t : ℝ) : ℝ := count (t^3) - K₃*t - C₄*t^((3:ℝ)/4)

def incr (H t : ℝ) : ℝ := centered (t+H) - centered t

end Chan.Cubic
