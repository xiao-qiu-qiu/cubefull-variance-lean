import CubicMomentDefs

/-! The short, twisted eighth moment. -/

noncomputable section
namespace Chan.Cubic

def ShortEighth : Prop :=
  ∀ c C ξ δ : ℝ, 0 < c → c ≤ C → 0 < ξ → 3*ξ*Real.log (C/c) ≤ 1/4 → 0 < δ →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (U : ℕ) (L a b θ : ℝ), 1 ≤ U → 1 ≤ L →
      L ≤ Real.sqrt U → LogBox c C L a b →
      (∑ n ∈ band U, (level ξ θ L a b n)^4) ≤
        K * (U:ℝ)^δ * U * (U:ℝ)^((6:ℝ)/11)

end Chan.Cubic
