import CubicCompare

/-! Initial intervals in the real root coordinate, with an exact diagonal. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic
open SmallWindow

lemma root_square {H : ℝ} (hh : 0 < H) :
    (H^((3:ℝ)/8))^2 = H^((3:ℝ)/4) := by
  rw [← Real.rpow_mul_natCast hh.le]
  norm_num

lemma observed_first {T H L : ℝ} (hl : L ≤ T * Real.sqrt 2) :
    mean T L (observed T H) = mean T L (incr H) := by
  unfold mean
  rw [setIntegral_congr_fun measurableSet_Ioc (fun _ ht => observed_eq hl ht)]

lemma observed_second {T H L : ℝ} (hl : L ≤ T * Real.sqrt 2) :
    mean T L (fun t => observed T H t ^ 2) = mean T L (fun t => incr H t ^ 2) := by
  unfold mean
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc (fun _ ht => congrArg (fun x : ℝ => x^2)
    (observed_eq hl ht))

theorem local_law (hm : AllMoments) :
    ∃ J K : ℝ, 1 ≤ J ∧ 0 < K ∧ ∀ {T H L : ℝ}, Short T H → J ≤ T/H →
      T ≤ L → L ≤ T * Real.sqrt 2 →
      |mean T L (incr H)| ≤ K * H^((3:ℝ)/8) / (T/H)^((1:ℝ)/400000) ∧
      |mean T L (fun t => incr H t ^ 2) - (L-T)/T * diag H| ≤
        K * H^((3:ℝ)/4) / (T/H)^((1:ℝ)/400000) := by
  obtain ⟨J,hJ,hj⟩ := ready_threshold
  obtain ⟨A,hA,ha⟩ := retained_first
  obtain ⟨B,hB,hb⟩ := approximate hm cross_estimate
  obtain ⟨C,hC,hc⟩ := retained_second
  obtain ⟨D,hD,hd⟩ := retained_upper
  refine ⟨J,max (1+B+A) (D+2*B+C),hJ,by positivity,?_⟩
  intro T H L hs hJ' hl hu
  obtain ⟨n,q⟩ := hj hs hJ'
  have ht := hs.tpos
  have hh := hs.hpos
  have ht' := hs.jpos
  have hu' := hu.trans (upper_end ht)
  let M := (T/H)^((1:ℝ)/400000)
  have hM : 1 ≤ M := Real.one_le_rpow hs.joint (by norm_num)
  have hM2 : M^2 = (T/H)^((1:ℝ)/200000) := by
    unfold M
    rw [← Real.rpow_mul_natCast ht'.le]
    norm_num
  let S := mainSet T H n
  have hg := part_regular H S
  have hf := observed_reg T H
  have he : mean T L (fun t => (observed T H t - part H S t)^2) ≤
      B * H^((3:ℝ)/4) / M^2 := by
    rw [hM2]
    exact hb q hu
  constructor
  · have he' := he
    rw [← root_square hh] at he'
    have h1 := compare_first ht hl hu' hf hg hM (by positivity) he'
    rw [observed_first hu] at h1
    have h2 := (ha q hl hu').trans (hs.weaken (by positivity) (by norm_num :
      (1:ℝ)/400000 ≤ 1/200000))
    have htri (x y : ℝ) : |x| ≤ |y| + |x-y| := by
      simpa using abs_add_le y (x-y)
    refine (htri (mean T L (incr H)) (mean T L (part H S))).trans ?_
    refine (add_le_add h2 h1).trans ?_
    unfold M
    rw [← add_div,← add_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith [le_max_left (1+B+A) (D+2*B+C)])
      (by positivity)
  · have h1 := compare_second ht hf hg hM hB (by positivity) he (hd q hl hu')
    rw [observed_second hu] at h1
    have h2 := (hc q hl hu').trans (hs.weaken (by positivity) (by norm_num :
      (1:ℝ)/400000 ≤ 1/200000))
    refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans ?_)
    unfold M
    rw [← add_div,← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right ..) (by positivity)) (by positivity)

end Chan.Cubic
