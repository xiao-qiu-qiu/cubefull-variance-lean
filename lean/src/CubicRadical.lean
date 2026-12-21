import CubicLocalAvg

/-! Quartic estimate for the two-term radical phase in a short log sum. -/

noncomputable section
namespace Chan.Cubic
open Transition

def radicalPhase (ξ : ℝ) (m n : ℕ) : ℝ :=
  2 * Real.sqrt ξ * Real.sqrt m * Real.sqrt n +
    (m * Real.sqrt m) / (12 * Real.sqrt ξ * Real.sqrt n)

def radicalIndices (M : ℝ) := Finset.Icc ⌈M⌉₊ ⌊2*M⌋₊

def radicalWave (ξ M : ℝ) (z : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ radicalIndices M, z m n * exponential (radicalPhase ξ m n)

structure CoeffBound (U : ℕ) (M B : ℝ) (z : ℕ → ℕ → ℂ) : Prop where
  size : ∀ m ∈ radicalIndices M, ∀ n ∈ wideBand U, ‖z m n‖ ≤ B
  change : ∀ m ∈ radicalIndices M,
    (∑ n ∈ wideBand U, ‖z m (n+1) - z m n‖) ≤ B

def RadicalFourth : Prop :=
  ∀ ξ K δ : ℝ, 0 < ξ → 1 ≤ K → 0 < δ →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : ℕ) (M B : ℝ) (z : ℕ → ℕ → ℂ), 1 ≤ U →
      1 ≤ M → M ≤ K * (U:ℝ)^((5:ℝ)/11) → 0 < B → CoeffBound U M B z →
      (∑ n ∈ wideBand U, ‖radicalWave ξ M z n‖^4) ≤
        C * (U:ℝ)^δ * (U:ℝ)^((8:ℝ)/11) * (U*M) * B^4

end Chan.Cubic
