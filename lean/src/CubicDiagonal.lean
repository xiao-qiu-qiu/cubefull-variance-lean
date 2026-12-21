import CubicDefs
import CubicDiagDivisors
import CubicSieve

/-!
# Asymptotic for the full cube-full diagonal

At fixed c the grid parameter is S = H^(3/4) / c^(5/4). The binary sieve
evaluates the limiting density on this grid. Dropping the restrictions
on b gives a bound independent of S, leaving a summable c^(-5/4) tail.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Chan.Cubic

namespace Diag

def sifted (S : ℝ) (c : ℕ) : ℝ :=
  ∑' b : ℕ, if good b c then sample S b else 0

lemma sifted_bound {S : ℝ} (hS : 0 < S) (c : ℕ) :
    ‖sifted S c‖ ≤ ∫ x in Ioi 0, envelope x := by
  refine le_trans ?_ ((Real.le_norm_self _).trans (mass_bound hS))
  apply tsum_of_norm_bounded (hasSum_sample hS)
  intro b
  split_ifs
  · exact (Real.norm_of_nonneg (sample_nonneg hS b)).le
  · rw [norm_zero]
    exact sample_nonneg hS b

lemma sifted_limit {c : ℕ} (hc : 0 < c) :
    Tendsto (fun S => sifted S c) atTop (𝓝 (wt c * ∫ x in Ioi 0, kernel x)) := by
  let a (h : ℕ) := ∑ k ∈ c.divisors, g h k
  have ha : HasSum (fun h : ℕ => a h / h) (wt c) := by
    rw [wt_sieve hc]
    simp only [a, Finset.sum_div]
    exact hasSum_sum (f := fun k h : ℕ => g h k / (h : ℝ))
      (fun k _ => (summable_g_div k).hasSum)
  have ht := divisor_limit ha.summable
  rw [ha.tsum_eq] at ht
  refine ht.congr (fun S => ?_)
  apply tsum_congr
  intro b
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [sample_zero]
  · unfold a
    rw [Finset.sum_comm, ← q_sieve hb hc]
    simp only [ite_mul, one_mul, zero_mul]

private lemma kernel_scaled {H : ℝ} (hH : 0 ≤ H) (b c : ℕ) :
    kernel (b / (H ^ ((3 : ℝ) / 4) / (c : ℝ) ^ ((5 : ℝ) / 4))) =
      F (H / base (b, c)) := by
  rw [kernel, show (-4 : ℝ) / 3 = -(4/3) by norm_num, Real.rpow_neg (by positivity),
    Real.div_rpow (by positivity) (by positivity), inv_div,
    Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hH,
    ← Real.rpow_mul (Nat.cast_nonneg c), show (3 : ℝ) / 4 * (4/3) = 1 by norm_num,
    Real.rpow_one, show (5 : ℝ) / 4 * (4/3) = 5/3 by norm_num, ← div_mul_eq_div_div_swap]
  rfl

def contribution (H : ℝ) (c : ℕ) : ℝ :=
  sifted (H ^ ((3 : ℝ) / 4) / (c : ℝ) ^ ((5 : ℝ) / 4)) c / (c : ℝ) ^ ((5 : ℝ) / 4)

lemma contribution_eq {H : ℝ} (hH : 0 ≤ H) (c : ℕ) :
    contribution H c = (∑' b : ℕ, if good b c then F (H / base (b, c)) else 0) /
      H ^ ((3 : ℝ) / 4) := by
  rw [contribution, sifted, ← tsum_div_const, ← tsum_div_const]
  apply tsum_congr
  intro b
  split_ifs with hb
  · have hc : 0 < c := Nat.pos_of_ne_zero hb.2.1.ne_zero
    have hp : 0 < (c : ℝ) ^ ((5 : ℝ) / 4) := by positivity
    rw [sample, kernel_scaled hH, ← div_mul_eq_div_div, div_mul_cancel₀ _ hp.ne']
  · simp

lemma diag_eq {H : ℝ} (hH : 0 ≤ H) :
    diag H / H ^ ((3 : ℝ) / 4) = ∑' c : ℕ, contribution H c := by
  let d (i : Base) := if good i.1 i.2 then F (H / base i) else 0
  have hs : Summable d := summable_diag hH
  have he : diag H = ∑' c : ℕ, ∑' b : ℕ, d (b, c) := by
    calc
      _ = ∑' i : Base, d i.swap := ((Equiv.prodComm ℕ ℕ).tsum_eq d).symm
      _ = _ := hs.prod_symm.tsum_prod
  rw [he, ← tsum_div_const]
  exact tsum_congr fun c => (contribution_eq hH c).symm

lemma contribution_limit (c : ℕ) : Tendsto (fun H => contribution H c) atTop
    (𝓝 (wt c / (c : ℝ) ^ ((5 : ℝ) / 4) * ∫ x in Ioi 0, kernel x)) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [contribution, Real.zero_rpow (by norm_num : (5 : ℝ) / 4 ≠ 0)]
  have ht : Tendsto (fun H : ℝ => H ^ ((3 : ℝ) / 4) / (c : ℝ) ^ ((5 : ℝ) / 4))
      atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/4)).atTop_div_const (by positivity)
  rw [div_mul_eq_mul_div]
  exact ((sifted_limit hc).comp ht).div_const _

lemma contribution_bound {H : ℝ} (hH : 0 < H) (c : ℕ) :
    ‖contribution H c‖ ≤ (∫ x in Ioi 0, envelope x) / (c : ℝ) ^ ((5 : ℝ) / 4) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [contribution, Real.zero_rpow (by norm_num : (5 : ℝ) / 4 ≠ 0)]
  rw [contribution, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _)]
  exact div_le_div_of_nonneg_right (sifted_bound (by positivity) c) (by positivity)

end Diag

open Diag

/-- The full diagonal in the cube-root window, with both base indices unbounded. -/
theorem diagonal_limit :
    Tendsto (fun H : ℝ => diag H / H ^ ((3 : ℝ) / 4)) atTop (𝓝 V₃) := by
  have hs := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 5/4)
  have ht : Tendsto (fun H => ∑' c : ℕ, contribution H c) atTop
      (𝓝 (∑' c : ℕ, wt c / (c : ℝ) ^ ((5 : ℝ) / 4) * ∫ x in Ioi 0, kernel x)) := by
    refine tendsto_tsum_of_dominated_convergence
      (hs.const_div (∫ x in Ioi 0, envelope x)) contribution_limit ?_
    filter_upwards [eventually_gt_atTop 0] with H hH
    exact contribution_bound hH
  rw [tsum_mul_right] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with H hH
  exact (diag_eq hH.le).symm

end Chan.Cubic
