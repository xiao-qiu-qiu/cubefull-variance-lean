import CubicLogSum

/-! Common definitions for the finite logarithmic moment estimates. -/

noncomputable section
namespace Chan.Cubic
open Transition

def band (U : ℕ) : Finset ℕ := Finset.Ico U (2*U)

def twist (ξ θ r a b : ℝ) : ℂ :=
  ∑ n ∈ lattice a b, exponential (ξ * r * Real.log n + θ * n)

def level (ξ θ L a b : ℝ) (n : ℕ) : ℝ :=
  ‖twist ξ θ n a b‖^2 / L

def levelD (ξ L a b : ℝ) (n : ℕ) : ℝ :=
  (‖remSum ξ n a b‖ / mass L)^2

def clipCost (R x : ℝ) : ℝ := min (R * x^2) (x^6)

/-- Widths of a fixed log box, independent of the height parameter. -/
structure LogBox (c C L a b : ℝ) : Prop where
  scale : 0 < L
  lo : c*L ≤ a
  span : a ≤ b
  hi : b ≤ C*L

end Chan.Cubic
