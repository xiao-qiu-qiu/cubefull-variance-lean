import CubicCover
import CubicRest

/-! Summing the rectangular errors before replacing the cut by the count. -/

noncomputable section
open MeasureTheory Finset
namespace Chan.Cubic

theorem grid_energy (hm : AllMoments) (hc : CrossEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H : ℝ} {n : ℕ}, Ready T H n →
      energy T (fun t => mainCut (2^n) H t - part H (mainSet T H n) t) ≤
        C * H^((3:ℝ)/4) / (T/H)^((1:ℝ)/200000) := by
  obtain ⟨C,hC,h⟩ := rest_energy hm hc
  refine ⟨C,hC,?_⟩
  intro T H n q
  have hs := q.toShort
  have ht := hs.tpos
  have hh := hs.hpos
  have hj := hs.jpos
  simp only [rest_sum]
  have he := energy_sum ht (grid n) (fun _ => 1) (u := rest T H)
    (fun j _ => rest_regular ..) (fun _ _ => by norm_num)
  simp only [inv_one,one_mul,sum_const,nsmul_eq_mul,mul_one] at he
  let M := C * H^((3:ℝ)/4) / (T/H)^((1:ℝ)/100000)
  have hm0 : 0 < M := by unfold M; positivity
  have hz : ∑ j ∈ grid n, energy T (rest T H j) ≤ (grid n).card * M := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum
      (s := grid n) (fun j _ => h hs q.slack j)
  refine he.trans ((mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans ?_)
  rw [← mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_right q.loss hm0.le).trans_eq ?_
  unfold M
  rw [show (1:ℝ)/100000 = 1/200000 + 1/200000 by norm_num,Real.rpow_add hj]
  field_simp

lemma energy_interval {T L : ℝ} (ht : 0 < T) (hl : L ≤ T * Real.sqrt 2)
    {f : ℝ → ℝ} (hf : Regular f) :
    (∫ t in Set.Ioc T L, f t^2) / T ≤ energy T f := by
  have hsub : Set.Ioc T L ⊆ Set.Ioc T (T * Real.sqrt 2) := Set.Ioc_subset_Ioc_right hl
  have hu := hf.square.wt ht
  have h1 := setIntegral_mono_on ((hf.square.on_Ioc T L).const_mul T)
    (hu.mono_set hsub) measurableSet_Ioc (fun t h =>
      mul_le_mul_of_nonneg_right (by linarith [h.1] : T ≤ 2*t) (sq_nonneg (f t)))
  have h2 := setIntegral_mono_set hu (s := Set.Ioc T L)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
      exact mul_nonneg (mul_nonneg (by norm_num) (ht.trans h.1).le) (sq_nonneg _))
    (Filter.Eventually.of_forall fun _ h => hsub h)
  rw [integral_const_mul] at h1
  rw [energy,le_div_iff₀ (by positivity)]
  refine Eq.trans_le ?_ (h1.trans h2)
  field_simp

end Chan.Cubic
