import CubicRadical
noncomputable section
open Finset
namespace Chan.Cubic
def spectrumSet (K : ℝ) (U : ℕ) := Finset.Icc 1 ⌊K*(U:ℝ)^((5:ℝ)/11)⌋₊
def radicalPoly (ξ K : ℝ) (U : ℕ) (z : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ spectrumSet K U, z m n * Transition.exponential (radicalPhase ξ m n)
structure SpectralCoeff (K B : ℝ) (U : ℕ) (z : ℕ → ℕ → ℂ) : Prop where
  size : ∀ m ∈ spectrumSet K U, ∀ n ∈ wideBand U, ‖z m n‖ ≤ B / ((U:ℝ)*m)^((1:ℝ)/4)
  change : ∀ m ∈ spectrumSet K U,
    (∑ n ∈ wideBand U, ‖z m (n+1) - z m n‖) ≤ B / ((U:ℝ)*m)^((1:ℝ)/4)
def RadicalAggregate : Prop :=
  ∀ ξ K δ : ℝ, 0 < ξ → 1 ≤ K → 0 < δ →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : ℕ) (B : ℝ) (z : ℕ → ℕ → ℂ), 1 ≤ U →
      0 < B → SpectralCoeff K B U z →
      (∑ n ∈ wideBand U, ‖radicalPoly ξ K U z n‖^4) ≤
        C * (U:ℝ)^δ * (U:ℝ)^((8:ℝ)/11) * B^4

end Chan.Cubic
