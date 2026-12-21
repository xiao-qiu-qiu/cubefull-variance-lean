import CubicDefs

/-! Real frequencies and the two collections of small bases. -/

noncomputable section
namespace Chan.Cubic

structure Short (T H : ℝ) : Prop where
  hh : 1 ≤ H
  ht : H ≤ T
  range : H^9 ≤ (T/H)^7

def maxBase (T H : ℝ) : ℝ := 8 * H * (T/H)^((1:ℝ)/75)

def harmonics (T H : ℝ) : ℕ := ⌊(T/H)^8⌋₊

def oscWeight (T : ℝ) (m n : ℕ) (i j : Base) : ℝ :=
  min 1 (1 / (T * |(m:ℝ)/base i - (n:ℝ)/base j|))

def crossWeight (T : ℝ) (M : ℕ) (S : Finset Base) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
    (1/(m:ℝ)) * (1/(n:ℝ)) * ∑ i ∈ S, ∑ j ∈ S, oscWeight T m n i j

def Dominant (T H : ℝ) (S : Finset Base) : Prop :=
  ∀ i ∈ S, good i.1 i.2 ∧ base i ≤ maxBase T H ∧
    (i.1 : ℝ) ≤ 2 * H^((3:ℝ)/4) * (T/H)^((1:ℝ)/100) ∧
    (i.2 : ℝ) ≤ 2 * (T/H)^((1:ℝ)/50)

def Minor (T H : ℝ) (S : Finset Base) : Prop :=
  ∃ X Y : ℝ, 1 ≤ X ∧ 1 ≤ Y ∧ X * Y ≤ 4 * H^((3:ℝ)/4) / (T/H)^((1:ℝ)/100) ∧
    ∀ i ∈ S, good i.1 i.2 ∧ base i ≤ maxBase T H ∧ (i.1:ℝ) ≤ X ∧ (i.2:ℝ) ≤ Y

end Chan.Cubic
