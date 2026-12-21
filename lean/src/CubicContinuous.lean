import CubicCut
import CubicCount
import CubicContTail

/-!
# A finite cutoff for the doubly centered increment

The two exact series for the centered increment are compared to their
finite versions term by term. Each continuous row has an initial piece
and one unbounded piece, whose starting point depends on the fifth-power
base. This keeps the lower endpoint of the main integral exactly 1/2.
-/

noncomputable section
open MeasureTheory Set

namespace Chan.Cubic

namespace Cont

private lemma cutoff_error {ι : Type} [DecidableEq ι] {f : ι → ℝ} {X E : ℝ}
    (hf : HasSum f X) (s : Finset ι) (g : ι → ℝ) {m : ι → ℝ} (hm : Summable m)
    (he : ∀ i, |f i - (if i ∈ s then g i else 0)| ≤ E * m i) :
    |X - ∑ i ∈ s, g i| ≤ E * ∑' i, m i := by
  have hg : HasSum (fun i => if i ∈ s then g i else 0) (∑ i ∈ s, g i) := by
    have heq : (∑ i ∈ s, if i ∈ s then g i else 0) = ∑ i ∈ s, g i :=
      Finset.sum_congr rfl fun _ hi => ite_eq_left hi
    rw [← heq]
    exact hasSum_sum_of_ne_finset_zero fun _ hi => ite_eq_right hi
  rw [← Real.norm_eq_abs]
  apply (hf.sub hg).norm_le_of_bounded (hm.hasSum.mul_left E)
  intro i
  rw [Real.norm_eq_abs]
  exact he i

def discreteMajorant (i : Base) : ℝ :=
  10 * (1 / (i.1 : ℝ) ^ ((7 : ℝ)/6) * (1 / (i.2 : ℝ) ^ ((3 : ℝ)/2)))

def continuousMajorant (c : ℕ) : ℝ :=
  1 / zeta 2 * (7 / (c : ℝ) ^ ((25 : ℝ)/24) + 120 / (c : ℝ) ^ ((3 : ℝ)/2))

lemma summable_discreteMajorant : Summable discreteMajorant := by
  have hb := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 7/6)
  have hc := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3/2)
  exact (hb.mul_of_nonneg hc (fun _ => by positivity) (fun _ => by positivity)).mul_left 10

lemma summable_continuousMajorant : Summable continuousMajorant := by
  have hl := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 25/24)
  have hu := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3/2)
  exact ((hl.const_div 7).add (hu.const_div 120)).mul_left _

variable {T H t : ℝ} {N : ℕ}

lemma discrete_error (w : Window T H t) (hN : T^12 ≤ (N : ℝ)) :
    |count ((t+H)^3) - count (t^3) - K₃*H - part H (bases N N) t| ≤
      H / T ^ ((1 : ℝ)/3) * ∑' i, discreteMajorant i := by
  have hT := zero_lt_one.trans_le w.one_le_T
  have hH := zero_lt_one.trans_le w.one_le_H
  have ht := hT.trans_le w.t_ge
  refine cutoff_error (count_diff ht.le hH.le) (bases N N) (fun i => diff H (base i) t)
    summable_discreteMajorant ?_
  intro i
  have hpos : 0 ≤ H / T ^ ((1 : ℝ)/3) * discreteMajorant i := by
    unfold discreteMajorant
    positivity
  by_cases hs : i ∈ bases N N
  · rw [ite_eq_left hs, ite_eq_left (mem_bases.mp hs).2.2.2.2, sub_self, abs_zero]
    exact hpos
  rw [ite_eq_right hs, sub_zero]
  split_ifs with hi
  · have hb : (1 : ℝ) ≤ i.1 := Nat.one_le_cast_iff_ne_zero.mpr hi.1.ne_zero
    have hc : (1 : ℝ) ≤ i.2 := Nat.one_le_cast_iff_ne_zero.mpr hi.2.1.ne_zero
    have hout : N < i.1 ∨ N < i.2 := by
      by_contra! h
      exact hs (mem_bases.mpr ⟨Nat.one_le_cast.mp hb, h.1, Nat.one_le_cast.mp hc, h.2, hi⟩)
    exact high_point w ((by norm_num : (1 : ℝ)/2 ≤ 1).trans hb) hc
      (hout.imp (fun h => hN.trans (Nat.cast_le.mpr h.le))
        (fun h => hN.trans (Nat.cast_le.mpr h.le)))
  · rw [abs_zero]
    exact hpos

private lemma continuous_row (w : Window T H t) (hN : T^12 ≤ (N : ℝ))
    {c : ℕ} (hc : 0 < c) :
    |(∫ v in Ioi 0, diff H (period v c) t) -
      (if c ∈ Finset.Icc 1 N then ∫ v in Ioc (1/2) (N : ℝ), diff H (period v c) t else 0)| ≤
      H / T ^ ((1 : ℝ)/3) *
        (7 / (c : ℝ) ^ ((25 : ℝ)/24) + 120 / (c : ℝ) ^ ((3 : ℝ)/2)) := by
  have ht := zero_lt_one.trans_le (w.one_le_T.trans w.t_ge)
  have hH := zero_lt_one.trans_le w.one_le_H
  have hc' : (1 : ℝ) ≤ c := Nat.one_le_cast.mpr hc
  have hc0 := zero_lt_one.trans_le hc'
  have hi := diff_integrableOn_Ioi ht hH.le hc0
  have hhalf : (0 : ℝ) ≤ 1/2 := by norm_num
  have hi' := hi.mono_set (Ioi_subset_Ioi hhalf)
  have hlo := low_bound w.one_le_T w.t_ge hH hc0
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi hi'
  rw [intervalIntegral.integral_of_le hhalf] at hsplit
  rw [← hsplit, mul_add]
  split_ifs with hmem
  · have hN' : (1 : ℝ)/2 ≤ N :=
      (by norm_num : (1 : ℝ)/2 ≤ 1).trans (hc'.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hmem).2))
    have hh := intervalIntegral.integral_interval_add_Ioi hi' (hi'.mono_set (Ioi_subset_Ioi hN'))
    rw [intervalIntegral.integral_of_le hN'] at hh
    rw [← hh, add_comm (∫ v in Ioc (1/2) (N : ℝ), diff H (period v c) t),
      ← add_assoc, add_sub_cancel_right]
    exact (abs_add_le _ _).trans (add_le_add hlo (high_integral w hN' hc' (.inl hN)))
  · have hlt : N < c := lt_of_not_ge fun h => hmem (Finset.mem_Icc.mpr ⟨hc, h⟩)
    rw [sub_zero]
    exact (abs_add_le _ _).trans (add_le_add hlo
      (high_integral w le_rfl hc' (.inr (hN.trans (Nat.cast_le.mpr hlt.le)))))

lemma continuous_error (w : Window T H t) (hN : T^12 ≤ (N : ℝ)) :
    |C₄ * ((t+H) ^ ((3 : ℝ)/4) - t ^ ((3 : ℝ)/4)) -
      ∑ c ∈ Finset.Icc 1 N, wt c * ∫ v in Ioc (1/2) (N : ℝ), diff H (period v c) t| ≤
      H / T ^ ((1 : ℝ)/3) * ∑' c, continuousMajorant c := by
  have hT := zero_lt_one.trans_le w.one_le_T
  have ht := hT.trans_le w.t_ge
  have hH := zero_lt_one.trans_le w.one_le_H
  have hz := Chan.Diagonal.zeta_pos (by norm_num : (1 : ℝ) < 2)
  refine cutoff_error (continuous_diff ht hH.le) (Finset.Icc 1 N)
    (fun c => wt c * ∫ v in Ioc (1/2) (N : ℝ), diff H (period v c) t)
    summable_continuousMajorant ?_
  intro c
  rw [← mul_ite_zero, ← mul_sub, abs_mul, abs_of_nonneg (Diag.wt_nonneg c), continuousMajorant]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hw : wt 0 = 0 := by simp [wt]
    rw [hw, zero_mul]
    positivity
  rw [mul_left_comm (H / _)]
  exact mul_le_mul (Diag.wt_le c) (continuous_row w hN hc) (abs_nonneg _) (by positivity)

end Cont

open Cont

/-- Uniform replacement of the centered increment by the finite cutoff. -/
theorem cut_bound : ∃ C : ℝ, 0 < C ∧ ∀ (T H : ℝ) (N : ℕ) (t : ℝ),
    2 ≤ T → 1 ≤ H → H ≤ T → T^12 ≤ (N : ℝ) → T ≤ t → t ≤ 2*T →
    |incr H t - mainCut N H t| ≤ C * H / T ^ ((1 : ℝ)/3) := by
  have hz := Chan.Diagonal.zeta_pos (by norm_num : (1 : ℝ) < 2)
  have hd : 0 ≤ ∑' i, discreteMajorant i :=
    tsum_nonneg fun _ => by unfold discreteMajorant; positivity
  have hc : 0 < ∑' c, continuousMajorant c :=
    summable_continuousMajorant.tsum_pos (fun _ => by unfold continuousMajorant; positivity)
      1 (by unfold continuousMajorant; positivity)
  refine ⟨_, add_pos_of_nonneg_of_pos hd hc, ?_⟩
  intro T H N t hT hH hHT hN ht ht'
  have w : Window T H t := ⟨by linarith, hH, hHT, ht, ht'⟩
  have he : incr H t - mainCut N H t =
      (count ((t+H)^3) - count (t^3) - K₃*H - part H (bases N N) t) -
      (C₄ * ((t+H) ^ ((3 : ℝ)/4) - t ^ ((3 : ℝ)/4)) -
        ∑ c ∈ Finset.Icc 1 N, wt c * ∫ v in Ioc (1/2) (N : ℝ), diff H (period v c) t) := by
    unfold incr centered mainCut
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (discrete_error w hN)
    (continuous_error w hN)).trans_eq ?_)
  ring

end Chan.Cubic
