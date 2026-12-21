import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

namespace Chan.Transition

/-- The additive character with positive sign. -/
def exponential (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * x * Complex.I)

end Chan.Transition
