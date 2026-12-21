import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Nat.Squarefree

/-!
# Squarefull counts and the real short-window variance

We use the real Dirichlet series for zeta only in its interval of absolute
convergence. The integration measure in the problem is Lebesgue measure.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open MeasureTheory
namespace Chan

def squarefull (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p

instance (n : ℕ) : Decidable (squarefull n) := by
  unfold squarefull
  infer_instance

def Q (x : ℝ) : ℝ := (((Finset.Icc 1 ⌊x⌋₊).filter squarefull).card : ℝ)

def zeta (s : ℝ) : ℝ := ∑' n : ℕ, 1 / ((n:ℝ) + 1)^s

def K : ℝ := zeta (3/2) / zeta 3

def V : ℝ := 4 * zeta (4/3) / (3 * zeta 2) *
  ∫ u in Set.Ioi (0:ℝ), Real.sinc (Real.pi * u) ^ 2 * u ^ ((1:ℝ)/3)

def variance (X H : ℝ) : ℝ :=
  (∫ x in Set.Ioc X (2 * X),
    (Q (x + 2 * Real.sqrt x * H + H ^ 2) - Q x - K * H) ^ 2) / X

def p32 (u : ℝ) : ℝ := u ^ ((3:ℝ)/2)

def saw (u : ℝ) : ℝ := (⌊u⌋ : ℝ) - u

def df (H b t : ℝ) : ℝ := saw ((t + H) / p32 b) - saw (t / p32 b)

def F (u : ℝ) : ℝ := Int.fract u * (1 - Int.fract u)

def sf (N : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter Squarefree

def small (R t : ℝ) : ℝ := ∑ b ∈ sf ⌊R ^ 41⌋₊, df (R ^ 60) b t

def diag (R : ℝ) : ℝ := ∑ b ∈ sf ⌊R ^ 41⌋₊, F (R ^ 60 / p32 b)

def D (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, g n) - ∫ u in Set.Ioc a b, g u

def energy (T : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ t in Set.Ioc T (T * Real.sqrt 2), 2 * t * (g t)^2) / T^2

def initialSum (q x : ℝ) (j : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 j, (saw (q*x*n) - saw (x*n))

def maxPrefix (N : ℕ) (q x : ℝ) : ℝ :=
  (Finset.range (N+1)).sup' (by simp) (fun j => |initialSum q x j|)

def MaxBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ q : ℝ, 1 ≤ q → q ≤ 2 →
    (∫ x in Set.Ioc (1/1024:ℝ) 1024, (maxPrefix N q x)^2) ≤
      C * (q-1) * (N:ℝ)^2 * (1 + Real.log (2+(N:ℝ)))^3

def ratio (a b q x : ℝ) : ℝ :=
  D a b fun u => D a b (fun v => Set.indicator (Set.Ioc (x*u) (q*x*u)) (fun _ => (1:ℝ)) v)

def RatioBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a b q : ℝ,
    0 < a → a ≤ b → b ≤ 256*a → 1/2 ≤ b → 1 ≤ q → q ≤ 2 →
    (∫ x in Set.Ioc (1/1024:ℝ) 1024, (ratio a b q x)^2) ≤
      C * (q-1) * b^2 * (1 + Real.log (2+b))^3

def BlockBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T H L W : ℝ,
    1 ≤ T → 0 < H → 16*H ≤ T → 1/2 ≤ L → 1 ≤ W → p32 (W*L) ≤ 16*T →
    energy T (fun t => D L (2*L) fun u => df H (W*u) t) ≤
      C * (H/T) * (T / p32 (W*L)) * L * (1 + Real.log (2+T+L))^3

def SpacingBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R T : ℝ, 2 ≤ R → R^120 ≤ T →
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (m:ℝ) ≤ R^46 → (n:ℝ) ≤ R^46 →
      (∑ b ∈ sf ⌊R^41⌋₊, ∑ d ∈ sf ⌊R^41⌋₊,
        if b = d ∧ m = n then 0 else
          min 1 (1 / (T * |(m:ℝ) / p32 b - (n:ℝ) / p32 d|))) ≤ C * R^39

end Chan
