import CubicSize

/-! Restricting a single length path to any fixed positive height block. -/

noncomputable section
open Filter Real
namespace Chan.Cubic

lemma short_of_bound {T H : ℝ} (ht : 1 ≤ T) (hh : 1 ≤ H)
    (hb : H ≤ T^((7:ℝ)/16)) : Short T H := by
  have hp := zero_lt_one.trans_le ht
  have hq := zero_lt_one.trans_le hh
  have hm := log_le_log hq hb
  rw [log_rpow hp] at hm
  refine ⟨hh,hb.trans ((Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (7:ℝ)/16 ≤ 1)).trans_eq (rpow_one T)),?_⟩
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,log_div hp.ne' hq.ne']
  norm_num
  linarith only [hm]

lemma short_path {α : Type} {l : Filter α} {T H : α → ℝ} {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (ht : Tendsto T l atTop) (hh : Tendsto H l atTop)
    (hr : ∀ᶠ i in l, H i ≤ (T i)^((7:ℝ)/16-ε)) :
    (∀ᶠ i in l, Short (a*T i) (H i)) ∧ Tendsto (fun i => a*T i/H i) l atTop := by
  have hT : Tendsto (fun i => a*T i) l atTop := ht.const_mul_atTop ha
  have hep := (tendsto_rpow_atTop hε).comp ht
  have hsize : ∀ᶠ i in l, H i ≤ (a*T i)^((7:ℝ)/16) := by
    filter_upwards [hr,ht.eventually (eventually_gt_atTop 0),
      hep.eventually (eventually_ge_atTop (1 / a^((7:ℝ)/16)))] with i hb hp h
    change 1 / a^((7:ℝ)/16) ≤ (T i)^ε at h
    rw [mul_rpow ha.le hp.le]
    refine hb.trans ?_
    rw [rpow_sub hp,div_le_iff₀ (by positivity),mul_right_comm]
    exact le_mul_of_one_le_left (by positivity) (by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp h)
  constructor
  · filter_upwards [hsize,hT.eventually (eventually_ge_atTop 1),
      hh.eventually (eventually_ge_atTop 1)] with i hb h1 h2
    exact short_of_bound h1 h2 hb
  · have hu := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/16)).comp hT
    refine tendsto_atTop_mono' l ?_ hu
    filter_upwards [hsize,hT.eventually (eventually_gt_atTop 0),
      hh.eventually (eventually_gt_atTop 0)] with i hb hp hq
    change (a*T i)^((9:ℝ)/16) ≤ a*T i/H i
    refine le_trans ?_ (div_le_div_of_nonneg_left hp.le hq hb)
    rw [show (9:ℝ)/16 = 1-7/16 by norm_num,rpow_sub hp,rpow_one]

lemma rate_zero {α : Type} {l : Filter α} {J : α → ℝ} (hj : Tendsto J l atTop)
    (K : ℝ) :
    Tendsto (fun i => K / (J i)^((1:ℝ)/400000)) l (nhds 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num)).comp hj)

end Chan.Cubic
