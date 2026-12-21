import CubicCore
import ChanMaxMass

/-! Choosing the simultaneous cutoff with at most a small power loss. -/

noncomputable section
open Filter Finset
namespace Chan.Cubic

structure Ready (T H : ℝ) (n : ℕ) : Prop extends Short T H where
  two : 2 ≤ T
  slack : Room T H
  size : T^12 ≤ ((2^n : ℕ):ℝ)
  loss : ((grid n).card:ℝ)^2 ≤ (T/H)^((1:ℝ)/200000)

lemma grid_size (n : ℕ) : ((grid n).card:ℝ)^2 = ((n:ℝ)+1)^4 := by
  simp [grid]
  ring

lemma slack_eventually : ∀ᶠ J : ℝ in atTop,
    4*J^((1:ℝ)/105) ≤ J^((1:ℝ)/100) := by
  have h := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100-1/105)
  filter_upwards [h.eventually (eventually_ge_atTop 4),eventually_gt_atTop 0] with J hu hj
  calc
    _ ≤ J^((1:ℝ)/100-1/105)*J^((1:ℝ)/105) :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by rw [← Real.rpow_add hj,sub_add_cancel]

lemma depth_eventually : ∀ᶠ J : ℝ in atTop,
    (60*Real.log J)^4 ≤ J^((1:ℝ)/200000) := by
  have h := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ)<1/200000)).def
    (show (0:ℝ)<1/60^4 by positivity)
  filter_upwards [h,eventually_gt_atTop 0] with J hu hj
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hj.le _)] at hu
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hu
  rw [mul_pow,mul_comm,← le_div_iff₀ (by positivity : (0:ℝ)<60^4)]
  refine (le_abs_self _).trans ?_
  simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hu

theorem ready_eventually :
    ∀ᶠ J : ℝ in atTop, ∀ T H : ℝ, Short T H → T/H = J → ∃ n, Ready T H n := by
  filter_upwards [slack_eventually,depth_eventually,eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with J hsl hdep hj hj'
  rintro T H hs rfl
  have ht := hs.tpos
  have ht2 : 2 ≤ T := hj.trans (div_le_self ht.le hs.hh)
  have h12 := one_le_pow₀ (by linarith : 1 ≤ T) (n := 12)
  have hn := Nat.le_ceil (T^12)
  obtain ⟨n,h1,_,h3⟩ := Maximal.dyadic_cover (Nat.one_le_cast.mp (h12.trans hn))
  refine ⟨n,hs,ht2,hsl,hn.trans (Nat.cast_le.mpr h1),?_⟩
  have hsize : 2+(⌈T^12⌉₊:ℝ) ≤ T^14 := by
    rw [show (14:ℕ) = 12+2 by rfl,pow_add]
    have h4 : 4 ≤ T^2 := by nlinarith
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ T^12),h12,
      mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ T^12)]
  have hlog := Real.log_le_log (by positivity) hsize
  rw [Real.log_pow] at hlog
  norm_num at hlog
  rw [grid_size]
  exact (pow_le_pow_left₀ (by positivity) (by
    linarith only [hlog,hs.log_large,h3,hj'] : (n:ℝ)+1 ≤ 60*Real.log (T/H)) 4).trans hdep

theorem ready_threshold :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ {T H : ℝ}, Short T H → J ≤ T/H → ∃ n, Ready T H n := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ready_eventually
  exact ⟨max 1 J,le_max_left ..,fun {T H} hs hj =>
    hJ (T/H) (le_trans (le_max_right ..) hj) T H hs rfl⟩

end Chan.Cubic
