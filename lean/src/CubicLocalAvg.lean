import CubicEightDefs

/-! A triangular cutoff for the short eighth moment. -/

noncomputable section
namespace Chan.Cubic
open Transition

def smoothWidth (U : ℕ) : ℝ := (U:ℝ)^((3:ℝ)/11)

def wideBand (U : ℕ) : Finset ℕ := Finset.Icc ⌈(U:ℝ)/2⌉₊ (3*U)

def triangle (G ξ h x : ℝ) : ℝ := max 0 (1 - 4*G*ξ*Real.log (1+h/x))

def shortRow (G ξ a b h r : ℝ) : ℂ :=
  ∑ n ∈ lattice a (b-h), (triangle G ξ h n : ℂ) *
    exponential (ξ*r*Real.log (1+h/n))

def localError (U : ℕ) (ξ θ L a b : ℝ) (r : ℕ) : ℂ :=
  (∑ h ∈ Finset.Icc 1 ⌊b⌋₊, exponential (θ*h) *
    shortRow (smoothWidth U) ξ a b h r) / (L:ℂ)

def LocalFourth : Prop :=
  ∀ c C ξ δ : ℝ, 0 < c → c ≤ C → 0 < ξ → 3*ξ*Real.log (C/c) ≤ 1/4 → 0 < δ →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (U : ℕ) (L a b θ : ℝ), 1 ≤ U → 1 ≤ L →
      L ≤ Real.sqrt U → LogBox c C L a b →
      (∑ n ∈ wideBand U, ‖localError U ξ θ L a b n‖^4) ≤
        K * (U:ℝ)^δ * (U:ℝ)^((8:ℝ)/11)

end Chan.Cubic
