import CubicApprox
import CubicCross
import CubicDiagTail

/-! The first two moments of the retained sum. -/

noncomputable section
open Filter MeasureTheory Set
namespace Chan.Cubic
open SmallWindow

lemma cross_estimate : CrossEstimate := cross_bound_400

lemma diagonal_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {H : ℝ}, 0 < H → |diag H| ≤ K * H^((3:ℝ)/4) := by
  let E := ∫ x in Ioi 0, Diag.envelope x
  have hs := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<5/4)).const_div E
  let M := ∑' c : ℕ, E / (c:ℝ)^((5:ℝ)/4)
  refine ⟨|M|+1,by positivity,?_⟩
  intro H hh
  rw [← div_le_iff₀ (by positivity),← show |diag H / H^((3:ℝ)/4)| = |diag H| / H^((3:ℝ)/4) by
    rw [abs_div,abs_of_pos (by positivity : 0 < H^((3:ℝ)/4))],Diag.diag_eq hh.le,← Real.norm_eq_abs]
  exact (tsum_of_norm_bounded hs.hasSum (Diag.contribution_bound hh)).trans
    ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))

theorem retained_second :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H L : ℝ} {n : ℕ}, Ready T H n → T ≤ L → L ≤ 2*T →
      |mean T L (fun t => part H (mainSet T H n) t ^ 2) - (L-T)/T * diag H| ≤
        C * H^((3:ℝ)/4) / (T/H)^((1:ℝ)/200000) := by
  obtain ⟨K,hK,hk⟩ := cross_estimate
  obtain ⟨A,hA,ha⟩ := small_second hK
  obtain ⟨B,hB,hb⟩ := core_tail
  refine ⟨A+B,by positivity,?_⟩
  intro T H L n q hl hu
  have hs := q.toShort
  have ht := hs.tpos
  have hh := hs.hpos
  have hd := Or.inl (b := Minor T H (mainSet T H n)) (hs.dominant q.slack n)
  have h1 := ha T H L _ hs hl hu hd (hk T H _ hs hd)
  have h2 := hb T H n hs q.size
  have h3 := hs.weaken (by positivity : 0 ≤ A * H^((3:ℝ)/4))
    (by norm_num : (1:ℝ)/200000 ≤ 1/800)
  have h4 := hs.weaken (by positivity : 0 ≤ B * H^((3:ℝ)/4))
    (by norm_num : (1:ℝ)/200000 ≤ 1/10000)
  rw [add_mul,add_div]
  refine (abs_sub_le _ _ _).trans (add_le_add (h1.trans h3) ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hl) ht.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (length_le ht hu)).trans (h2.trans h4)

theorem retained_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H L : ℝ} {n : ℕ}, Ready T H n → T ≤ L → L ≤ 2*T →
      mean T L (fun t => part H (mainSet T H n) t ^ 2) ≤ C * H^((3:ℝ)/4) := by
  obtain ⟨A,hA,ha⟩ := retained_second
  obtain ⟨B,hB,hb⟩ := diagonal_bound
  refine ⟨A+B,by positivity,?_⟩
  intro T H L n q hl hu
  have hs := q.toShort
  have ht := hs.tpos
  have hh := hs.hpos
  have h1 := ((le_abs_self _).trans (ha q hl hu)).trans
    (div_le_self (by positivity) (Real.one_le_rpow hs.joint (by norm_num)))
  have h2 := (mul_le_mul_of_nonneg_left (hb hh)
    (div_nonneg (sub_nonneg.mpr hl) ht.le)).trans
      (mul_le_of_le_one_left (by positivity) (length_le ht hu))
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self (diag H))
    (div_nonneg (sub_nonneg.mpr hl) ht.le)
  linarith only [h1,h2,h3]

theorem retained_first :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H L : ℝ} {n : ℕ}, Ready T H n → T ≤ L → L ≤ 2*T →
      |mean T L (part H (mainSet T H n))| ≤
        C * H^((3:ℝ)/8) / (T/H)^((1:ℝ)/200000) := by
  obtain ⟨A,hA,ha⟩ := small_first
  refine ⟨A,hA,?_⟩
  intro T H L n q hl hu
  have hs := q.toShort
  have := hs.hpos
  exact (ha T H L _ hs hl hu (Or.inl (hs.dominant q.slack n))).trans
    (hs.weaken (by positivity) (by norm_num))

end Chan.Cubic
