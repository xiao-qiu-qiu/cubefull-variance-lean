import CubicPrice

/-! Summation of the pointwise mixed bound over one band. -/

noncomputable section
open Finset
namespace Chan.Cubic

def basicCost (S : Finset ℕ) (R N M : ℝ) (f : ℕ → ℝ) : Prop :=
  (∑ n ∈ S, f n^2) ≤ M * R ∧
  (∑ n ∈ S, f n^4) ≤ M * R * R^((6:ℝ)/11) ∧
  (∑ n ∈ S, clipCost R (f n)) ≤ M * R * N^2

theorem basicCost.sum {S : Finset ℕ} {R N M : ℝ} {f : ℕ → ℝ}
    (h : basicCost S R N M f) (hr : 0 < R) (hn : 0 < N) :
    (∑ n ∈ S, tests R N (f n)) ≤ 3 * (M * R) := by
  obtain ⟨h1,h2,h3⟩ := h
  have h2' := (div_le_iff₀ (by positivity)).mpr h2
  have h3' := (div_le_iff₀ (by positivity)).mpr h3
  simp only [tests,sum_add_distrib,← sum_div]
  linarith only [h1,h2',h3']

theorem mixed_band {S : Finset ℕ} {R G B D N M : ℝ} {u v t : ℕ → ℝ}
    (hr : 1 ≤ R) (hg : 1 ≤ G) (hm : 1 ≤ M) (hb : 0 < B) (hd : 0 < D) (hn : 0 < N)
    (hx : B * D^2 ≤ G^3 * R^((7:ℝ)/12)) (hz : N * D ≤ G^4) (hs : (S.card:ℝ) ≤ R)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hv : ∀ i ∈ S, 0 ≤ v i) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hu' : basicCost S R B M u) (hv' : basicCost S R D M v) (ht' : basicCost S R N M t)
    (hc : (∑ n ∈ S, v n ^ 3) ≤ M * R * max 1 (D^3/R)) :
    (∑ n ∈ S, u n * v n * t n) ≤ 11 * (M * R) * G^((71:ℝ)/72) := by
  have hr' := zero_lt_one.trans_le hr
  have h1 : (∑ _ ∈ S, (1:ℝ)) ≤ M*R := by
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact hs.trans (le_mul_of_one_le_left hr'.le hm)
  have h3 := (div_le_iff₀ (by positivity)).mpr hc
  have hG := zero_lt_one.trans_le hg
  calc
    _ ≤ ∑ i ∈ S, momentMajorant R B D N (u i) (v i) (t i) * G^((71:ℝ)/72) :=
      sum_le_sum fun i hi => mixed_point hr hg hb hd hn hx hz (hu _ hi) (hv _ hi) (ht _ hi)
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simp only [momentMajorant,sum_add_distrib,← sum_div]
      linarith only [h1,h3,hu'.sum hr' hb,hv'.sum hr' hd,ht'.sum hr' hn]

/-- Covers a long counting axis by a pointwise discrepancy estimate. -/
theorem mixed_flat {S : Finset ℕ} {R M : ℝ} {u v t : ℕ → ℝ}
    (hm : 0 ≤ M) (ht : ∀ i ∈ S, t i ≤ M)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hv : ∀ i ∈ S, 0 ≤ v i)
    (hu' : (∑ i ∈ S, u i^2) ≤ M * R)
    (hv' : (∑ i ∈ S, v i^2) ≤ M * R) :
    (∑ i ∈ S, u i * v i * t i) ≤ M * R * M := by
  have hp : (∑ i ∈ S, u i*v i) ≤ M * R := by
    have h : ∑ i ∈ S, 2*(u i*v i) ≤ ∑ i ∈ S, (u i^2 + v i^2) :=
      sum_le_sum fun i _ => by linarith only [sq_nonneg (u i-v i)]
    rw [← mul_sum,sum_add_distrib] at h
    linarith only [h,hu',hv']
  exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ht i hi)
    (mul_nonneg (hu i hi) (hv i hi))).trans
    (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hp hm)

end Chan.Cubic
