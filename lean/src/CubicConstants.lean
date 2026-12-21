import CubicLaw

/-! Absolute convergence, signs and integrability in native notation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Classical
namespace Chan.Cubic

lemma rate_pos : 0 < K₃ := by
  apply summable_rate.tsum_pos (fun i => by unfold base period; split <;> positivity) (1,1)
  simp [good,base,period]

lemma correction_neg : C₄ < 0 := by
  have hn (x : ℝ) : 0 ≤ -Cont.profile 1 1 x := by
    unfold Cont.profile saw
    exact neg_nonneg.mpr (sub_nonpos.mpr (Int.floor_le _))
  have hi := Cont.profile_integrable (t := 1) (c := 1) zero_lt_one zero_lt_one
  have hp : 0 < ∫ x in Ioi 0, -Cont.profile 1 1 x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hn) hi.neg).mpr
    have hsub : Ioi (1:ℝ) ⊆ Function.support (fun x => -Cont.profile 1 1 x) ∩ Ioi 0 := by
      intro x hx
      have hx' : 0 < x := zero_lt_one.trans hx
      have hu : 1 < period x 1 := by
        rw [period,Real.one_rpow,mul_one]
        exact Real.one_lt_rpow (mem_Ioi.mp hx) (by norm_num)
      have hv : 0 < 1 / period x 1 := one_div_pos.mpr (zero_lt_one.trans hu)
      have hw := Int.floor_eq_zero_iff.mpr ⟨hv.le,(div_lt_one (zero_lt_one.trans hu)).mpr hu⟩
      refine ⟨?_,hx'⟩
      rw [Function.mem_support,Cont.profile,saw,hw,Int.cast_zero,zero_sub,neg_neg]
      exact hv.ne'
    exact lt_of_lt_of_le (by simp : 0 < volume (Ioi (1 : ℝ))) (measure_mono hsub)
  rw [integral_neg,Cont.integral_profile zero_lt_one zero_lt_one,Real.one_rpow,Real.one_rpow,
    div_one,mul_one] at hp
  exact mul_neg_of_neg_of_pos (neg_pos.mp hp) A₃_pos

theorem constants :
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
    Summable r ∧ Summable d ∧ IntegrableOn G (Ioi 0) ∧
    0 < K ∧ 0 < A ∧ 0 < V ∧ C < 0 := by
  simpa only [C₄,K₃,good,base,period,V₃,A₃,wt,dens,F,
    zeta_eq_riemannZeta_re (by norm_num : (1:ℝ) < 2),
    show ((2 : ℝ) : ℂ) = 2 by norm_num] using!
    And.intro summable_rate (And.intro summable_wt (And.intro kernel_integrable
      (And.intro rate_pos (And.intro A₃_pos (And.intro variance_pos correction_neg)))))

theorem integrability :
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
    let C := (riemannZeta ((3:ℂ)/4)).re * A
    let W := fun H t : ℝ => Q ((t+H)^3) - Q (t^3) - K*H
    let D := fun H t : ℝ => W H t - C * ((t+H)^((3:ℝ)/4) - t^((3:ℝ)/4))
    ∀ a b T H : ℝ, ∀ w : ℝ → ℝ, 0 < a → a ≤ b → BoundedVariationOn w (Icc a b) →
      IntegrableOn w (Ioc a b) ∧
      IntegrableOn (fun u => w u * u^((-1:ℝ)/2)) (Ioc a b) ∧
      IntegrableOn (fun u => w u * D H (T*u)) (Ioc a b) ∧
      IntegrableOn (fun u => w u * (D H (T*u))^2) (Ioc a b) ∧
      IntegrableOn (fun u => w u * (W H (T*u))^2) (Ioc a b) := by
  dsimp only
  intro a b T H w ha hab hw
  simpa only [increment_formula,oneTerm,count_native,C₄,K₃,good,base,period,A₃,wt,dens,
    zeta_eq_riemannZeta_re (by norm_num : (1:ℝ) < 2),
    show ((2 : ℝ) : ℂ) = 2 by norm_num] using!
    law_integrable T H ha hab hw

end Chan.Cubic
