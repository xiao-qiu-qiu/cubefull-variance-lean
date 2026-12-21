import CubicDefs

/-! Simultaneous cutoffs and a local subtraction on the four-power axis. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic

def localMean (H B D t : ℝ) : ℝ :=
  ∑ c ∈ Finset.Ioc ⌊D⌋₊ ⌊2*D⌋₊,
    wt c * ∫ x in Ioc B (2*B), diff H (period x c) t

def residual (H B D t : ℝ) : ℝ :=
  part H (box B D) t - localMean H B D t

def mainCut (N : ℕ) (H t : ℝ) : ℝ :=
  part H (bases N N) t - ∑ c ∈ Finset.Icc 1 N,
    wt c * ∫ x in Ioc (1/2) (N:ℝ), diff H (period x c) t

end Chan.Cubic
