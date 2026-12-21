import CubicComplete
import CubicObservation
import CubicContinuous

/-! A genuine mean-square approximation uniform on every initial interval. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic

def observed (T H : ℝ) : ℝ → ℝ := (Ioc T (T*Real.sqrt 2)).indicator (incr H)

lemma observed_reg (T H : ℝ) : Regular (observed T H) :=
  restrict_incr T (T*Real.sqrt 2) H continuous_id

lemma observed_eq {T H L t : ℝ} (hl : L ≤ T*Real.sqrt 2) (ht : t ∈ Ioc T L) :
    observed T H t = incr H t :=
  indicator_of_mem (Ioc_subset_Ioc_right hl ht) _

theorem approximate (hm : AllMoments) (hc : CrossEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H L : ℝ} {n : ℕ}, Ready T H n → L ≤ T*Real.sqrt 2 →
      (∫ t in Ioc T L, (observed T H t - part H (mainSet T H n) t)^2) / T ≤
        C * H^((3:ℝ)/4) / (T/H)^((1:ℝ)/200000) := by
  obtain ⟨A,hA,ha⟩ := grid_energy hm hc
  obtain ⟨B,hB,hb⟩ := cut_bound
  refine ⟨2*A+8*B^2,by positivity,?_⟩
  intro T H L n q hl
  have hs := q.toShort
  have ht := hs.tpos
  have hh := hs.hpos
  have hj := hs.jpos
  let N := (2:ℕ)^n
  let S := mainSet T H n
  have hu := cut_regular N H
  have hv := part_regular H S
  have hw := observed_reg T H
  have h0 : ∀ t ∈ Ioc T (T*Real.sqrt 2),
      |mainCut N H t - observed T H t| ≤ B * (H / T ^ ((1:ℝ)/3)) := by
    intro t h
    rw [observed_eq le_rfl h,abs_sub_comm,← mul_div_assoc]
    exact hb T H N t q.two hs.hh hs.ht q.size h.1.le (h.2.trans (upper_end ht))
  have h1 := energy_le_of_bound ht (hu.sub hw) h0
  have h2 := hs.tail_sq.trans (hs.weaken (by positivity) (by norm_num :
    (1:ℝ)/200000 ≤ 1/100000))
  have h3 := ha q
  have he : (fun t => observed T H t - part H S t) = fun t =>
      (mainCut N H t - part H S t) - (mainCut N H t - observed T H t) := by
    funext t
    ring
  refine (energy_interval ht hl (hw.sub hv)).trans ?_
  rw [he]
  refine (sub_energy ht (hu.sub hv) (hu.sub hw)).trans ?_
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg B)
  rw [mul_pow] at h1
  simp only [N,S,div_eq_mul_inv] at h1 h3 h4 ⊢
  linarith only [h1,h3,h4]

end Chan.Cubic
