import CubicRaw

/-! The positive frequency bands for a sieved rectangle. -/

noncomputable section
open Finset
namespace Chan.Cubic

def normalizer (H B D h k : ℝ) : ℝ :=
  H^((3:ℝ)/4) / (B*D) * mass (B/h)^2 * mass (D/k)^2

namespace Large

variable {T H B D h k R M : ℝ} {U : ℕ} (q : Large T H B D)

include q

theorem norm_nonneg (h k : ℝ) : 0 ≤ normalizer H B D h k := by
  have hp := q.hpos
  have hb := q.bpos
  have hd := q.dpos
  unfold normalizer
  positivity

theorem wt_nonneg (h k : ℝ) : 0 ≤ weight T B D h k :=
  mul_nonneg (mul_nonneg q.apos.le (sq_nonneg _)) (sq_nonneg _)

theorem normalize (hr : T/H ≤ R) (h k : ℝ) :
    weight T B D h k / R * allowance T H B D R = normalizer H B D h k := by
  unfold weight normalizer
  rw [← q.balance hr]
  ring

theorem shorten (hr : T/H ≤ R) (h k : ℝ) :
    weight T B D h k / R *
      (R^((1:ℝ)/200000))^2 * allowance T H B D R^((71:ℝ)/72) ≤
        normalizer H B D h k / R^((1:ℝ)/30000) := by
  have hp := q.rpos hr
  have hg := q.allow_pos hr
  have he : (R^((1:ℝ)/200000))^2 * R^((1:ℝ)/30000) ≤
      allowance T H B D R^((1:ℝ)/72) := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) (q.margin hr) (by norm_num : (0:ℝ)≤1/72))
    rw [← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le (q.rone hr) (by norm_num)
  rw [le_div_iff₀ (by positivity),← q.normalize hr]
  have hw := div_nonneg (q.wt_nonneg h k) hp.le
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ allowance T H B D R^((71:ℝ)/72))) hw
  rw [← Real.rpow_add hg,show (1:ℝ)/72 + 71/72 = 1 by norm_num,Real.rpow_one] at ht
  convert ht using 1
  ring

theorem band_raw (hh : 1 ≤ h) (hk : 1 ≤ k) (hu : 1 ≤ U) (hm : 1 ≤ M)
    (ha : AxisBounds U (max (T/H) U) (T/period B D) M (aLevel (T/period B D)))
    (hb : AxisBounds U (max (T/H) U) (B/h) M (bLevel (B/h)))
    (hd : AxisBounds U (max (T/H) U) (D/k) M (cLevel (D/k))) :
    let R := max (T/H) (U:ℝ)
    (∑ n ∈ band U, fullCost T H B D h k n) ≤
      1048576 * weight T B D h k / R^2 *
        (27 * (M^2 * R) * allowance T H B D R ^ ((71:ℝ)/72)) := by
  intro R
  have hr : T/H ≤ R := le_max_left _ _
  have hw := q.wt_nonneg h k
  have he := q.with_continuous hr hu (le_max_right _ _) hm
    (div_le_self q.bpos.le hh) (div_le_self q.dpos.le hk)
    (fun _ => levelD_nonneg ..) (fun _ => levelD_nonneg ..) (fun _ => levelD_nonneg ..) hb hd ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 1048576 * weight T B D h k / R^2))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ hn => full_cost_le q hh hk hu hn

omit q in
lemma dyadic_log_box {X : ℝ} (hx : 0 < X) : LogBox (1/16) 16 X X (2*X) :=
  ⟨hx,by linarith,by linarith,by linarith⟩

omit q in
theorem positive_bands (hM : AllMoments) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H B D h k : ℝ} {U : ℕ}, Large T H B D → 1 ≤ h → 1 ≤ k →
      1 ≤ U → (∑ n ∈ band U, fullCost T H B D h k n) ≤
        C * (normalizer H B D h k / (max (T/H) (U:ℝ))^((1:ℝ)/30000)) := by
  obtain ⟨K,hK,hbnd⟩ := hM.uniform (by norm_num : (0:ℝ)<1/200000)
  have hK' := zero_lt_one.trans_le hK
  refine ⟨1048576*27*K^2,by positivity,?_⟩
  intro T H B D h k U hL hh hk hu
  let R := max (T/H) (U:ℝ)
  have hr : T/H ≤ R := le_max_left _ _
  have hr' := hL.rpos hr
  have hu' : (U:ℝ) ≤ R := le_max_right _ _
  have hm := one_le_mul_of_one_le_of_one_le hK
    (Real.one_le_rpow (hL.rone hr) (by norm_num : (0:ℝ) ≤ 1/200000))
  have hA : LogBox (1/16) 16 (T/period B D) (T/period B D/16) (16*(T/period B D)) :=
    ⟨hL.apos,by linarith,by linarith [hL.apos],le_rfl⟩
  have ha := hbnd U R hu hu' (1/256) _ _ _ (by simp) hA
  have hb := hbnd U R hu hu' ((4/3)/256) _ _ _ (by simp)
    (dyadic_log_box (div_pos hL.bpos (zero_lt_one.trans_le hh)))
  have hc := hbnd U R hu hu' ((5/3)/256) _ _ _ (by simp)
    (dyadic_log_box (div_pos hL.dpos (zero_lt_one.trans_le hk)))
  refine (hL.band_raw hh hk hu hm ha hb hc).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hL.shorten hr h k)
    (by positivity : 0 ≤ 1048576*27*K^2))
  dsimp only [R] at hr' ⊢
  field_simp
  ring_nf
  exact le_rfl

end Large
end Chan.Cubic
