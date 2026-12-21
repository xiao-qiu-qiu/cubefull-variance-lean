import CubicConstants
import CubicAllMoments
import CubicShortEighth
import CubicLocalRadical
import CubicRadicalFourth

/-!
# The variance of cube-full numbers in short root intervals

Both limit statements quantify over arbitrary paths of real heights and
lengths. The weights are fixed real functions of bounded variation. The
two-term theorem has no lower power restriction on the length.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Classical
namespace Chan.Cubic

theorem finite_moments : AllMoments :=
  all_moments (short_eighth_of_local (local_fourth_of_radical radical_fourth))

/-- The two-term mean and second moment. -/
theorem solution :
    let Q := fun x : ℝ => (((Finset.Icc 1 ⌊x⌋₊).filter fun n =>
      ∀ p : ℕ, Nat.Prime p → p ∣ n → p^3 ∣ n).card : ℝ)
    let r := fun i : ℕ × ℕ =>
      if Squarefree i.1 ∧ Squarefree i.2 ∧ Nat.Coprime i.1 i.2 then
        1 / ((i.1:ℝ)^((4:ℝ)/3) * (i.2:ℝ)^((5:ℝ)/3)) else 0
    let d := fun c : ℕ =>
      (if Squarefree c then 1 / (riemannZeta 2).re *
        ∏ p ∈ c.primeFactors, (p:ℝ)/(p+1:ℝ) else 0) / (c:ℝ)^((5:ℝ)/4)
    let K := ∑' i, r i
    let A := ∑' c, d c
    let F := fun z : ℝ => Int.fract z * (1 - Int.fract z)
    let G := fun u : ℝ => F (u^((-4:ℝ)/3))
    let V := A * ∫ u in Ioi 0, G u
    let C := (riemannZeta ((3:ℂ)/4)).re * A
    let W := fun H t : ℝ => Q ((t+H)^3) - Q (t^3) - K*H
    let D := fun H t : ℝ => W H t - C * ((t+H)^((3:ℝ)/4) - t^((3:ℝ)/4))
    ∀ {α : Type} {l : Filter α} (T H : α → ℝ) (a b ε : ℝ) (w : ℝ → ℝ),
    0 < a → a < b → BoundedVariationOn w (Icc a b) → 0 < ε →
    Tendsto T l atTop → Tendsto H l atTop →
    (∀ᶠ i in l, H i ≤ (T i)^((7:ℝ)/16-ε)) →
      Tendsto (fun i => (∫ u in Ioc a b, w u * D (H i) (T i*u)) / (H i)^((3:ℝ)/8))
        l (𝓝 0) ∧
      Tendsto (fun i => (∫ u in Ioc a b, w u * (D (H i) (T i*u))^2) / (H i)^((3:ℝ)/4))
        l (𝓝 (V * ∫ u in Ioc a b, w u)) := by
  dsimp only
  intro α l T H a b ε w ha hab hw hε ht hh hr
  simpa only [increment_formula,oneTerm,count_native,C₄,K₃,good,base,period,V₃,A₃,wt,dens,F,
    zeta_eq_riemannZeta_re (by norm_num : (1:ℝ) < 2),
    show ((2 : ℝ) : ℂ) = 2 by norm_num] using!
    joint_law finite_moments ha hab hw hε ht hh hr

/-- The critical drift after subtraction of the leading term alone. -/
theorem critical :
    let Q := fun x : ℝ => (((Finset.Icc 1 ⌊x⌋₊).filter fun n =>
      ∀ p : ℕ, Nat.Prime p → p ∣ n → p^3 ∣ n).card : ℝ)
    let r := fun i : ℕ × ℕ =>
      if Squarefree i.1 ∧ Squarefree i.2 ∧ Nat.Coprime i.1 i.2 then
        1 / ((i.1:ℝ)^((4:ℝ)/3) * (i.2:ℝ)^((5:ℝ)/3)) else 0
    let d := fun c : ℕ =>
      (if Squarefree c then 1 / (riemannZeta 2).re *
        ∏ p ∈ c.primeFactors, (p:ℝ)/(p+1:ℝ) else 0) / (c:ℝ)^((5:ℝ)/4)
    let K := ∑' i, r i
    let A := ∑' c, d c
    let F := fun z : ℝ => Int.fract z * (1 - Int.fract z)
    let G := fun u : ℝ => F (u^((-4:ℝ)/3))
    let V := A * ∫ u in Ioi 0, G u
    let C := (riemannZeta ((3:ℂ)/4)).re * A
    let W := fun H t : ℝ => Q ((t+H)^3) - Q (t^3) - K*H
    ∀ {α : Type} {l : Filter α} (T H : α → ℝ) (a b v : ℝ) (w : ℝ → ℝ),
    0 < a → a < b → BoundedVariationOn w (Icc a b) → 0 ≤ v →
    Tendsto T l atTop → Tendsto H l atTop →
    Tendsto (fun i => H i / (T i)^((2:ℝ)/5)) l (𝓝 v) →
      Tendsto (fun i => (∫ u in Ioc a b, w u * (W (H i) (T i*u))^2) / (H i)^((3:ℝ)/4))
        l (𝓝 (V * (∫ u in Ioc a b, w u) +
          9/16*C^2*v^((5:ℝ)/4) * ∫ u in Ioc a b, w u * u^((-1:ℝ)/2))) := by
  dsimp only
  intro α l T H a b v w ha hab hw hv ht hh hr
  simpa only [oneTerm,count_native,C₄,K₃,good,base,period,V₃,A₃,wt,dens,F,
    zeta_eq_riemannZeta_re (by norm_num : (1:ℝ) < 2),
    show ((2 : ℝ) : ℂ) = 2 by norm_num] using!
    critical_law finite_moments ha hab hw hv ht hh hr

end Chan.Cubic
