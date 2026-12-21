import CubicEnergy
import CubicRegular
import CubicSpectrumBound
import CubicRows

/-! Reassembling the two-variable sieve on a large rectangle. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic
open Block

private theorem row_bound (hm : AllMoments) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H B D h k : ℝ}, Large T H B D → 1 ≤ h → 1 ≤ k →
      energy T (row H B D h k) ≤ C * (normalizer H B D h k / (T/H)^((1:ℝ)/60000)) := by
  obtain ⟨C,hC,hc⟩ := full_cost_bound hm
  refine ⟨96*(256^2*C),by positivity,?_⟩
  intro T H B D h k hl hh hk
  have hl1 := hl.bpos
  have hl2 := hl.dpos
  have hh' := zero_lt_one.trans_le hh
  have hk' := zero_lt_one.trans_le hk
  have h1 : Narrow (fourAxis B h) := narrow_log (by positivity)
    (by linarith [div_pos hl1 hh']) (by norm_num) _
  have h2 : Narrow (countAxis (T/period B D)) := narrow_log
    (div_pos hl.apos (by norm_num)) (by linarith) (by norm_num) _
  have h3 : Narrow (fiveAxis D k) := narrow_log (by positivity)
    (by linarith [div_pos hl2 hk']) (by norm_num) _
  have hs := moving_spectral h1 h2 h3 hl.tpos hl.hpos hl.ht (hc hl hh hk)
  refine Eq.trans_le ?_ (hs.trans_eq (by ring))
  unfold energy
  apply congrArg (fun v => v/T^2)
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have he := recover_row hl.tpos hl.hpos hl.ht hl1 hl2 hh' hk' ht
  exact congrArg (fun x => 2*t*x^2) he.symm

private def rowWeight (B D : ℝ) (i : Base) : ℝ :=
  |g i.1 i.2| * mass (B/i.1) * mass (D/i.2)

private theorem rowWeight_nonneg {B D : ℝ} (hb : 0 < B) (hd : 0 < D) (i : Base) :
    0 ≤ rowWeight B D i := by unfold rowWeight mass; positivity

private lemma rowWeight_zero {B D : ℝ} (hb : 0 < B) (hd : 0 < D) (i : Base)
    (h : rowWeight B D i = 0) : g i.1 i.2 = 0 := by
  by_cases h₁ : i.1 = 0
  · simp [h₁]
  by_cases h₂ : i.2 = 0
  · simp [h₂]
  by_contra hg
  have hx := mass_pos (div_pos hb (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h₁)))
  have hy := mass_pos (div_pos hd (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h₂)))
  exact (ne_of_gt (mul_pos (mul_pos (abs_pos.mpr hg) hx) hy)) h

private theorem sieve_bound (hm : AllMoments) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H B D : ℝ}, Large T H B D →
      energy T (residual H B D) ≤
        C * (H^((3:ℝ)/4) / (T/H)^((1:ℝ)/60000)) * (B*D)^(2*δ) := by
  obtain ⟨A,hA,h⟩ := row_bound hm
  let S := ∑' i : Base, |g i.1 i.2| / ((i.1:ℝ)*i.2)^((1:ℝ)/2+δ)
  refine ⟨A*(1+S^2),by positivity,?_⟩
  intro T H B D q
  have hb := q.bpos
  have hd := q.dpos
  have hp := q.hpos
  have ht := q.tpos
  let M := A * (H^((3:ℝ)/4)/(B*D)) / (T/H)^((1:ℝ)/60000)
  let u (i : Base) (t : ℝ) := g i.1 i.2 * row H B D i.1 i.2 t
  have hm' : 0 ≤ M := by unfold M; positivity
  have hw := rowWeight_nonneg hb hd
  have hu (i : Base) : Regular (u i) := (row_regular ..).scale _
  have hz (i : Base) (hi : rowWeight B D i = 0) (t : ℝ) : u i t = 0 := by
    unfold u
    rw [rowWeight_zero hb hd i hi,zero_mul]
  have he (i : Base) (hi : 0 < rowWeight B D i) :
      energy T (u i) ≤ M * rowWeight B D i ^ 2 := by
    have hh : 1 ≤ i.1 := Nat.pos_of_ne_zero (by
      intro he
      simp [rowWeight,he] at hi)
    have hk : 1 ≤ i.2 := Nat.pos_of_ne_zero (by
      intro he
      simp [rowWeight,he] at hi)
    unfold u
    rw [energy_scale]
    refine (mul_le_mul_of_nonneg_left (h q (Nat.one_le_cast.mpr hh)
      (Nat.one_le_cast.mpr hk)) (sq_nonneg _)).trans_eq ?_
    unfold M normalizer rowWeight
    rw [mul_pow,mul_pow,sq_abs]
    ring
  have hs : Summable (rowWeight B D) := summable_g_min hb.le hd.le
  have he' := energy_series ht hm' (residual_regular H B D) hu
    (row_expansion hb hd H) hw hs hz he
  have hsum : (∑' i, rowWeight B D i) ≤ S * (B*D)^((1:ℝ)/2+δ) :=
    tsum_g_mass_le hb.le hd.le hδ hδ'
  refine he'.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg hw) hsum 2) hm').trans ?_)
  rw [mul_pow S,← Real.rpow_mul_natCast (by positivity),
    show ((1:ℝ)/2+δ)*(↑(2:ℕ):ℝ) = 1 + 2*δ by norm_num; ring,
    Real.rpow_add (by positivity),Real.rpow_one]
  calc
    _ = A*S^2 * (H^((3:ℝ)/4)/(T/H)^((1:ℝ)/60000)) * (B*D)^(2*δ) := by
      unfold M
      field_simp
    _ ≤ _ := by gcongr; linarith

theorem large_energy (hm : AllMoments) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H B D : ℝ}, Large T H B D →
      energy T (residual H B D) ≤ C * H^((3:ℝ)/4) / (T/H)^((1:ℝ)/100000) := by
  obtain ⟨C,hC,h⟩ := sieve_bound hm (by norm_num : (0:ℝ) < 1/1000000) (by norm_num)
  refine ⟨C*32,by positivity,?_⟩
  intro T H B D q
  have hp := q.hpos
  have ht := q.tpos
  have hb := q.bpos
  have hd := q.dpos
  have hj := div_pos ht hp
  have h0 : (B*D)^(2*((1:ℝ)/1000000)) * (T/H)^((1:ℝ)/100000) ≤
      32*(T/H)^((1:ℝ)/60000) := by
    have hv := Real.log_le_log (mul_pos hb hd) q.volume
    rw [Real.log_mul (by norm_num) ht.ne'] at hv
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow (mul_pos hb hd),Real.log_rpow hj,Real.log_rpow hj,
      Real.log_div ht.ne' hp.ne']
    linarith only [hv,q.hlog,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 32),
      Real.log_le_log hp q.ht]
  refine (h q).trans ?_
  rw [le_div_iff₀ (by positivity),← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ C * H^((3:ℝ)/4)) using 1 <;> ring

end Chan.Cubic
