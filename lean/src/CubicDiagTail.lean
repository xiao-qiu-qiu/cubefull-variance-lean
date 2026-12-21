import CubicCore
import CubicDiagonal

/-!
# Completing the cube-full diagonal

The core contains a rectangle in the two base indices. Above its upper
edge we bound a whole row using the diagonal envelope. To the right we
use the linear bound on the kernel. Both estimates leave the same
summable weight on the fifth-power base.
-/

noncomputable section
open MeasureTheory Real
open Finset (mem_biUnion mem_filter)
namespace Chan.Cubic

variable {T H : ℝ} {n b c : ℕ}

private lemma mem_main_rectangle (s : Short T H) (hn : T^12 ≤ ((2^n : ℕ) : ℝ))
    (hg : good b c) (hb : (b : ℝ) ≤ H^((3 : ℝ)/4) * (T/H)^((1 : ℝ)/250))
    (hc : (c : ℝ) ≤ (T/H)^((1 : ℝ)/500)) : (b, c) ∈ mainSet T H n := by
  have hh := s.hpos
  have hj := s.jpos
  have ht : T ≤ ((2^n : ℕ) : ℝ) := (le_self_pow₀ (s.hh.trans s.ht) (by decide)).trans hn
  have hbT : (b : ℝ) ≤ T := calc
    _ ≤ H * (T/H) := hb.trans (mul_le_mul (rpow_le_self_of_one_le s.hh (by norm_num))
      (rpow_le_self_of_one_le s.joint (by norm_num)) (by positivity) hh.le)
    _ = T := mul_div_cancel₀ _ hh.ne'
  have hcT : (c : ℝ) ≤ T := hc.trans ((rpow_le_self_of_one_le s.joint (by norm_num)).trans
    (div_le_self s.tpos.le s.hh))
  obtain ⟨j, hjn, hbj⟩ :=
    covered (Nat.pos_of_ne_zero hg.1.ne_zero) (Nat.cast_le.mp (hbT.trans ht))
  obtain ⟨k, hkn, hck⟩ :=
    covered (Nat.pos_of_ne_zero hg.2.1.ne_zero) (Nat.cast_le.mp (hcT.trans ht))
  refine mem_biUnion.mpr ⟨(j, k), mem_filter.mpr ⟨grid_mem.mpr ⟨hjn, hkn⟩, ?_⟩,
    mem_box.mpr ⟨hbj.1, hbj.2, hck.1, hck.2, hg⟩⟩
  have hd := hck.1.le.trans hc
  refine ⟨?_, hd.trans (rpow_le_rpow_of_exponent_le s.joint (by norm_num))⟩
  change width j * width k ^ 2 ≤ H^((3 : ℝ)/4) * (T/H)^((1 : ℝ)/105)
  refine (mul_le_mul (hbj.1.le.trans hb) (pow_le_pow_left₀ (width_pos k).le hd 2)
    (sq_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc, ← rpow_mul_natCast hj.le, ← rpow_add hj]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le s.joint (by norm_num))
    (by positivity)

private def rowScale (T H : ℝ) (c : ℕ) : ℝ :=
  H^((3 : ℝ)/4) / (T/H)^((1 : ℝ)/10000) * (1 / (c : ℝ)^((9 : ℝ)/8))

/-- Leave a convergent b-series after extracting the saving from the lower bound on b. -/
private lemma large_b (s : Short T H) (hg : good b c)
    (hb : H^((3 : ℝ)/4) * (T/H)^((1 : ℝ)/250) ≤ (b : ℝ)) :
    F (H / base (b, c)) ≤ rowScale T H c * (1 / (b : ℝ)^((1 : ℝ) + 1/2000)) := by
  have hh := s.hpos
  have hj := s.jpos
  have hb0 : 0 < (b : ℝ) := zero_lt_one.trans_le (Nat.one_le_cast_iff_ne_zero.mpr hg.1.ne_zero)
  have hc1 : 1 ≤ (c : ℝ) := Nat.one_le_cast_iff_ne_zero.mpr hg.2.1.ne_zero
  have hc0 := zero_lt_one.trans_le hc1
  have hx := log_le_log (by positivity) hb
  rw [log_mul (by positivity) (by positivity), log_rpow hh, log_rpow hj] at hx
  have hp := period_pos hb0 hc0
  refine (Diag.F_le_min (div_nonneg hh.le hp.le)).trans ((min_le_right _ _).trans ?_)
  unfold period rowScale
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_div hh.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hb0, log_rpow hc0, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_div one_ne_zero (by positivity), log_div one_ne_zero (by positivity),
    log_rpow hh, log_rpow hj, log_rpow hc0, log_rpow hb0, log_one]
  linarith only [hx, s.hlog, log_nonneg s.joint, log_nonneg hc1]

/-- For large c the full row already has the required saving. -/
private lemma large_c (s : Short T H) (hc : (T/H)^((1 : ℝ)/500) ≤ (c : ℝ)) :
    (∑' b : ℕ, if good b c then F (H / base (b, c)) else 0) ≤
      rowScale T H c * ∫ x in Set.Ioi 0, Diag.envelope x := by
  have hh := s.hpos
  have hj := s.jpos
  have hc0 : 0 < (c : ℝ) := lt_of_lt_of_le (by positivity) hc
  have hscale : H^((3 : ℝ)/4) / (c : ℝ)^((5 : ℝ)/4) ≤ rowScale T H c := by
    have hy := log_le_log (by positivity) hc
    rw [log_rpow hj] at hy
    unfold rowScale
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity), log_div one_ne_zero (by positivity),
      log_rpow hj, log_rpow hc0, log_rpow hc0, log_one]
    linarith only [hy, log_nonneg s.joint]
  have hm : 0 ≤ ∫ x in Set.Ioi 0, Diag.envelope x :=
    setIntegral_nonneg measurableSet_Ioi fun _ hx =>
      le_min zero_le_one (rpow_nonneg (Set.mem_Ioi.mp hx).le _)
  have hu := (Real.le_norm_self _).trans (Diag.contribution_bound hh c)
  rw [Diag.contribution_eq hh.le, div_le_iff₀ (by positivity)] at hu
  refine hu.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hscale hm))
  ring

/-- Uniform error on replacing the diagonal of the core by the full diagonal. -/
theorem core_tail : ∃ C : ℝ, 0 < C ∧ ∀ (T H : ℝ) (n : ℕ), Short T H →
    T^12 ≤ ((2^n : ℕ) : ℝ) →
    |(∑ i ∈ mainSet T H n, F (H / base i)) - diag H| ≤
      C * H^((3 : ℝ)/4) / (T/H)^((1 : ℝ)/10000) := by
  have hb := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 1 + 1/2000)
  have hc := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 9/8)
  let K := max (∑' b : ℕ, 1 / (b : ℝ)^((1 : ℝ) + 1/2000)) (∫ x in Set.Ioi 0, Diag.envelope x)
  have hK : 0 < K := (hb.tsum_pos (fun _ => by positivity) 1 (by positivity)).trans_le
    (le_max_left _ _)
  refine ⟨_, mul_pos hK (hc.tsum_pos (fun _ => by positivity) 1 (by positivity)), ?_⟩
  intro T H n s hn
  let d (i : Base) := if good i.1 i.2 then F (H / base i) else 0
  let S : Set Base := {i | i ∉ mainSet T H n}
  have hd : Summable d := summable_diag s.hpos.le
  have hd0 (i : Base) : 0 ≤ d i := by
    unfold d
    split_ifs
    · exact Diag.F_nonneg _
    · exact le_rfl
  have hsplit : (∑ i ∈ mainSet T H n, F (H / base i)) + ∑' i, S.indicator d i = diag H := by
    rw [← tsum_subtype]
    refine Eq.trans ?_ (hd.sum_add_tsum_subtype_compl (mainSet T H n))
    refine congrArg (· + ∑' i : S, d i) (Finset.sum_congr rfl ?_)
    intro i hi
    obtain ⟨j, _, hij⟩ := mem_biUnion.mp hi
    exact (ite_eq_left (mem_box.mp hij).2.2.2.2).symm
  have hu : 0 ≤ ∑' i, S.indicator d i :=
    tsum_nonneg (Set.indicator_nonneg fun i _ => hd0 i)
  rw [abs_sub_comm, ← hsplit, add_sub_cancel_left, abs_of_nonneg hu]
  have hs := (hd.indicator S).prod_symm
  have hh := s.hpos
  have hj := s.jpos
  calc
    _ = ∑' c : ℕ, ∑' b : ℕ, S.indicator d (b, c) := by
      rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (S.indicator d)]
      exact hs.tsum_prod
    _ ≤ H^((3 : ℝ)/4) / (T/H)^((1 : ℝ)/10000) * (∑' c : ℕ, 1 / (c : ℝ)^((9 : ℝ)/8)) * K := by
      refine hasSum_le (fun c => ?_) hs.prod.hasSum ((hc.hasSum.mul_left _).mul_right K)
      change (∑' b : ℕ, S.indicator d (b, c)) ≤ rowScale T H c * K
      have hscale : 0 ≤ rowScale T H c := by unfold rowScale; positivity
      rcases le_total ((T/H)^((1 : ℝ)/500)) (c : ℝ) with h|h
      · have hsub : S.indicator d ≤ d := Set.indicator_le_self' (fun i _ => hd0 i)
        refine ((hs.prod_factor c).tsum_le_tsum (fun b => hsub (b, c))
          (hd.prod_symm.prod_factor c)).trans ?_
        exact (large_c s h).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hscale)
      · refine (hasSum_le (fun b => ?_) (hs.prod_factor c).hasSum
          (hb.hasSum.mul_left (rowScale T H c))).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hscale)
        refine Set.indicator_apply_le' (fun hi => ?_) (fun _ => by positivity)
        change (if good b c then F (H / base (b, c)) else 0) ≤ _
        split_ifs with hg
        · exact large_b s hg (le_of_not_gt fun h' => hi (mem_main_rectangle s hn hg h'.le h))
        · positivity
    _ = _ := by ring

end Chan.Cubic
