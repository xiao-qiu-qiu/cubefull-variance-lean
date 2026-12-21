import CubicMinor
import CubicSieved
import CubicContDilation

/-! A uniform energy estimate outside the retained finite sum. -/

noncomputable section
open MeasureTheory
namespace Chan.Cubic

theorem mean_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H B D : ℝ}, Short T H → Room T H →
      1/2 ≤ B → 1/2 ≤ D → isSmall T H B D →
      energy T (localMean H B D) ≤ C * H^((3:ℝ)/4) / (T/H)^((1:ℝ)/100000) := by
  obtain ⟨C,hC,h⟩ := localMean_bound
  refine ⟨16*C^2,by positivity,?_⟩
  intro T H B D hs hr hb hd hl
  have ht := hs.tpos
  have hh := hs.hpos
  have hb' : 0 < B := by linarith
  have hd' : 0 < D := by linarith
  have h0 := hs.mean_sq le_rfl hb hd (hs.small_size hr hb hd hl).2
  have h1 : ∀ t ∈ Set.Ioc T (T*Real.sqrt 2),
      |localMean H B D t| ≤ C * ((H/T) * B * D) := by
    intro t hu
    refine (h H B D t (ht.trans hu.1) hh (hs.ht.trans hu.1.le) hb hd).trans ?_
    rw [← mul_assoc,← mul_assoc]
    gcongr
    exact hu.1.le
  refine (energy_le_of_bound ht (local_regular H B D) h1).trans ?_
  rw [mul_pow]
  have he := mul_le_mul_of_nonneg_left h0 (sq_nonneg C)
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

theorem far_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H B D : ℝ}, Short T H →
      1/2 ≤ B → 1/2 ≤ D → 16*T < period B D →
      energy T (residual H B D) ≤ C * H^((3:ℝ)/4) / (T/H)^((1:ℝ)/100000) := by
  obtain ⟨C,hC,h⟩ := residual_far_bound (by norm_num : (0:ℝ)<1/100) (by norm_num)
  refine ⟨4*C^2,by positivity,?_⟩
  intro T H B D hs hb hd hp
  have ht := hs.tpos
  have h1 : ∀ t ∈ Set.Ioc T (T*Real.sqrt 2),
      |residual H B D t| ≤ C * (H / T ^ ((1:ℝ)/3)) := by
    intro t hu
    refine (h H t B D hs.hpos.le (ht.trans hu.1).le hb hd
      (by linarith [hs.ht,hu.2,upper_end ht])).trans ?_
    rw [mul_assoc C,mul_assoc C]
    exact mul_le_mul_of_nonneg_left (hs.far_scale hb hd hp) hC.le
  refine (energy_le_of_bound ht (residual_regular H B D) h1).trans ?_
  rw [mul_pow]
  have he := mul_le_mul_of_nonneg_left hs.tail_sq (sq_nonneg C)
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

lemma rest_regular (T H : ℝ) (j : Base) : Regular (rest T H j) := by
  by_cases h : inCore T H j
  · unfold rest
    simp only [h,↓reduceIte]
    exact (residual_regular H _ _).sub (part_regular H _)
  · unfold rest
    simp only [h,↓reduceIte,sub_zero]
    exact residual_regular _ _ _

theorem rest_energy (hm : AllMoments) (hc : CrossEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H : ℝ}, Short T H → Room T H → ∀ j : Base,
      energy T (rest T H j) ≤ C * H^((3:ℝ)/4) / (T/H)^((1:ℝ)/100000) := by
  obtain ⟨A,hA,ha⟩ := large_energy hm
  obtain ⟨B,hB,hb⟩ := far_energy
  obtain ⟨C,hC,hmn⟩ := mean_energy
  obtain ⟨D,hD,hd⟩ := minor_energy hc
  refine ⟨A+B+2*(C+D),by positivity,?_⟩
  intro T H hs hr j
  have hh := hs.hpos
  have hj := hs.jpos
  let Q := H^((3:ℝ)/4) / (T/H)^((1:ℝ)/100000)
  have hq : 0 < Q := by unfold Q; positivity
  have h1 := width_min j.1
  have h2 := width_min j.2
  rw [mul_div_assoc]
  by_cases h : inCore T H j
  · have he : rest T H j = fun t => (-1:ℝ) * localMean H (width j.1) (width j.2) t := by
      funext t
      simp only [rest,h,↓reduceIte,residual,blockSet]
      ring
    rw [he,energy_scale]
    have hu := hmn hs hr h1 h2 h.1
    rw [mul_div_assoc] at hu
    exact (by norm_num; exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) hq.le))
  have he : rest T H j = residual H (width j.1) (width j.2) := by
    funext t
    simp [rest,h]
  rw [he]
  by_cases hl : isSmall T H (width j.1) (width j.2)
  · have he' := hs.minor_of_high hr h1 h2 hl (lt_of_not_ge fun h3 => h ⟨hl,h3⟩)
    have hu := hmn hs hr h1 h2 hl
    have hv := hd hs he'
    rw [mul_div_assoc] at hu hv
    refine (sub_energy hs.tpos (part_regular H _) (local_regular H _ _)).trans ?_
    change _ ≤ (A+B+2*(C+D))*Q
    change _ ≤ C*Q at hu
    change _ ≤ D*Q at hv
    linarith only [hu,hv,mul_pos hA hq,mul_pos hB hq]
  rcases le_or_gt (period (width j.1) (width j.2)) (16*T) with hp|hp
  · have hu := ha ⟨hs.ht,hs.hh,h1,h2,hs.range,(not_le.mp hl).le,hp⟩
    rw [mul_div_assoc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) hq.le)
  · have hu := hb hs h1 h2 hp
    rw [mul_div_assoc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) hq.le)

end Chan.Cubic
