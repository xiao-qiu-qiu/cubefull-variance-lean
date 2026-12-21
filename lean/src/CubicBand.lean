import CubicScale
import CubicMoments

/-! Summing the three discrepancy factors and the continuous third coordinate. -/

noncomputable section
open Finset
namespace Chan.Cubic

variable {T H B D R A M L Q : ℝ} {U : ℕ}

private lemma product_two {u t : ℕ → ℝ}
    (h1 : AxisBounds U R L M u) (h2 : AxisBounds U R A M t) :
    (∑ n ∈ band U, u n * t n) ≤ M * U := by
  have h : ∑ i ∈ band U, 2*(u i*t i) ≤ ∑ i ∈ band U, (u i^2 + t i^2) :=
    sum_le_sum fun i _ => by linarith only [sq_nonneg (u i-t i)]
  rw [← mul_sum,sum_add_distrib] at h
  linarith only [h,h1.second,h2.second]

lemma Large.product_three (h : Large T H B D) (hr : T/H ≤ R)
    (hu : (U:ℝ) ≤ R) (hm : 1 ≤ M) (hl : L ≤ B) (hq : Q ≤ D)
    {u v t : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n) (hv0 : ∀ n, 0 ≤ v n)
    (ht0 : ∀ n, 0 ≤ t n)
    (h1 : AxisBounds U R L M u) (h2 : AxisBounds U R Q M v)
    (h3 : AxisBounds U R (T/period B D) M t) :
    (∑ n ∈ band U, u n * v n * t n) ≤
      11 * (M^2 * R) * allowance T H B D R ^ ((71:ℝ)/72) := by
  have hM := zero_lt_one.trans_le hm
  have hR := h.rpos hr
  have hG := h.allow_pos hr
  have hs : ((band U).card:ℝ) ≤ R := by rwa [band_card]
  rcases le_total (T/period B D) R with ha|ha
  · have ha' := h.apos
    refine (mixed_band (h.rone hr) (h.allow_one hr) hm h.bpos h.dpos
      (div_pos hR ha') (h.first_size hr) (h.dual_size hr) hs
      (fun i _ => hu0 i) (fun i _ => hv0 i) (fun i _ => ht0 i)
      (h1.direct B h.hb hl) (h2.direct D h.hd hq) (h3.dual ha) (h2.third D h.hd hq)).trans ?_
    have hm2 : M ≤ M^2 := le_self_pow₀ hm (by decide)
    gcongr
  · refine (mixed_flat hM.le (h3.flat ha) (fun i _ => hu0 i) (fun i _ => hv0 i)
      (h1.direct B h.hb hl).1 (h2.direct D h.hd hq).1).trans ?_
    calc
      M * R * M ≤ 11 * (M^2*R) := by nlinarith [mul_pos (sq_pos_of_pos hM) hR]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow
        (h.allow_one hr) (by norm_num))

lemma Large.with_continuous (h : Large T H B D) (hr : T/H ≤ R)
    (hu : 1 ≤ U) (hu' : (U:ℝ) ≤ R) (hm : 1 ≤ M) (hl : L ≤ B) (hq : Q ≤ D)
    {u v t : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n) (hv0 : ∀ n, 0 ≤ v n)
    (ht0 : ∀ n, 0 ≤ t n)
    (h1 : AxisBounds U R L M u) (h2 : AxisBounds U R Q M v)
    (h3 : AxisBounds U R (T/period B D) M t) :
    (∑ n ∈ band U, (u n * v n * t n + (D/(U:ℝ)^2) * (u n * t n))) ≤
      27 * (M^2 * R) * allowance T H B D R ^ ((71:ℝ)/72) := by
  have hM := zero_lt_one.trans_le hm
  have hR := h.rpos hr
  have hG := h.allow_pos hr
  have hd := h.dpos
  have hU : (1:ℝ) ≤ U := by exact_mod_cast hu
  have hp := zero_lt_one.trans_le hU
  rw [sum_add_distrib,← mul_sum]
  have hc : D / (U:ℝ)^2 * (∑ n ∈ band U, u n * t n) ≤
      16 * (M^2 * R) * allowance T H B D R ^ ((71:ℝ)/72) := by
    calc
      _ ≤ D / (U:ℝ)^2 * (M * U) :=
        mul_le_mul_of_nonneg_left (product_two h1 h3) (by positivity)
      _ = D * (M / U) := by field_simp
      _ ≤ (16 * R * allowance T H B D R ^ ((71:ℝ)/72)) * M^2 :=
        mul_le_mul (h.last_size hr) ((div_le_self hM.le hU).trans
          (le_self_pow₀ hm (by decide))) (by positivity) (by positivity)
      _ = _ := by ring
  refine (add_le_add (h.product_three hr hu' hm hl hq hu0 hv0 ht0 h1 h2 h3) hc).trans_eq ?_
  ring

end Chan.Cubic
