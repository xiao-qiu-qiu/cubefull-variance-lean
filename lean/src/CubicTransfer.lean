import CubicMoments

/-!
# Transfer from a fixed family of twists

A comparison of amplitudes with total weight D transfers costs of degree at
most twelve in the amplitude. In particular the clipped cost needs only
monotonicity of its ratio to the amplitude.
-/

noncomputable section
open Finset
namespace Chan.Cubic.Exchange

def Cover (U : ℕ) (D : ℝ) (f : ℕ → ℝ) (g : ℝ → ℕ → ℝ) : Prop :=
  ∃ (s : Finset ℕ) (w θ : ℕ → ℝ), (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i) ≤ D ∧
    ∀ n ∈ band U, Real.sqrt (f n) ≤ D + ∑ i ∈ s, w i * Real.sqrt (g (θ i) n)

lemma Cover.mono {U : ℕ} {D E : ℝ} {f : ℕ → ℝ} {g : ℝ → ℕ → ℝ}
    (h : Cover U D f g) (he : D ≤ E) : Cover U E f g := by
  obtain ⟨s, w, θ, hw, hs, hb⟩ := h
  exact ⟨s, w, θ, hw, hs.trans he, fun n hn => (hb n hn).trans (add_le_add he le_rfl)⟩

structure Gauge (P : ℝ → ℝ) : Prop where
  nonneg : ∀ x : ℝ, 0 ≤ P (x ^ 2)
  zero : P 0 = 0
  unit : P 1 ≤ 1
  slope : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y * P (x ^ 2) ≤ x * P (y ^ 2)
  scale : ∀ {A : ℝ}, 1 ≤ A → ∀ x : ℝ, P ((A * x) ^ 2) ≤ A ^ 12 * P (x ^ 2)

lemma gauge_pow {p : ℕ} (hp : 1 ≤ p) (hp' : p ≤ 6) : Gauge (fun x => x ^ p) := by
  refine ⟨fun x => by positivity, zero_pow (by omega), (one_pow _).le, ?_, ?_⟩
  · intro x y hx hxy
    have hy := hx.trans hxy
    rw [← pow_mul, ← pow_mul, show 2 * p = 2 * p - 1 + 1 by omega, pow_succ', pow_succ',
      ← mul_assoc, ← mul_assoc, mul_comm y x]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (by positivity)
  · intro A hA x
    rw [mul_pow, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by omega)) (by positivity)

lemma gauge_clip {R : ℝ} (hR : 0 ≤ R) : Gauge (clipCost R) := by
  have h₂ := gauge_pow (by decide : 1 ≤ 2) (by decide)
  have h₆ := gauge_pow (by decide : 1 ≤ 6) (by decide)
  refine ⟨fun x => by unfold clipCost; positivity, by simp [clipCost],
    (min_le_right _ _).trans_eq (one_pow _), ?_, ?_⟩
  · intro x y hx hxy
    unfold clipCost
    rw [mul_min_of_nonneg _ _ (hx.trans hxy), mul_min_of_nonneg _ _ hx]
    apply min_le_min
    · rw [mul_left_comm y R, mul_left_comm x R]
      exact mul_le_mul_of_nonneg_left (h₂.slope hx hxy) hR
    · exact h₆.slope hx hxy
  · intro A hA x
    unfold clipCost
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply min_le_min
    · rw [mul_left_comm (A ^ 12) R]
      exact mul_le_mul_of_nonneg_left (h₂.scale hA x) hR
    · exact h₆.scale hA x

variable {P : ℝ → ℝ} {D : ℝ} {s : Finset ℕ} {w : ℕ → ℝ}

private lemma Gauge.pair (h : Gauge P) {x y : ℝ} (hx : 0 ≤ x) :
    y * P (x ^ 2) ≤ x * (P (x ^ 2) + P (y ^ 2)) := by
  rw [mul_add]
  rcases le_total y x with hxy | hxy
  · exact (mul_le_mul_of_nonneg_right hxy (h.nonneg x)).trans
      (le_add_of_nonneg_right (mul_nonneg hx (h.nonneg y)))
  · exact (h.slope hx hxy).trans (le_add_of_nonneg_left (mul_nonneg hx (h.nonneg x)))

private lemma Gauge.point (h : Gauge P) (hD : 1 ≤ D) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : (∑ i ∈ s, w i) ≤ D) {x : ℝ} (hx : 0 ≤ x) (y : ℕ → ℝ)
    (hb : 4 * D * x ≤ D + ∑ i ∈ s, w i * y i) :
    4 * D * P (x ^ 2) ≤ 2 * (D + ∑ i ∈ s, w i * P (y i ^ 2)) := by
  have hd := zero_lt_one.trans_le hD
  have hpos := sum_nonneg (s := s) fun i hi => mul_nonneg (hw i hi) (h.nonneg (y i))
  rcases hx.eq_or_lt with h0 | hx'
  · subst x
    rw [zero_pow (by decide : 2 ≠ 0), h.zero, mul_zero]
    positivity
  have hone : P (x ^ 2) ≤ x * (P (x ^ 2) + 1) := by
    have h1 := h.pair (y := 1) hx
    rw [one_mul, one_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h.unit) hx)
  have hsum : (∑ i ∈ s, w i * y i) * P (x ^ 2) ≤
      x * (D * P (x ^ 2) + ∑ i ∈ s, w i * P (y i ^ 2)) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ i ∈ s, x * (w i * P (x ^ 2) + w i * P (y i ^ 2)) := by
        refine sum_le_sum fun i hi => ?_
        rw [mul_assoc, ← mul_add, mul_left_comm x (w i)]
        exact mul_le_mul_of_nonneg_left (h.pair hx) (hw i hi)
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, ← sum_mul]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hs (h.nonneg x)) le_rfl) hx
  apply le_of_mul_le_mul_left _ hx'
  have H := mul_le_mul_of_nonneg_right hb (h.nonneg x)
  linarith only [H, hsum, mul_le_mul_of_nonneg_left hone hd.le]

/-- Use the same coefficients for every sample, then sum before charging the twists. -/
theorem Cover.transfer {U : ℕ} {f : ℕ → ℝ} {g : ℝ → ℕ → ℝ} {X : ℝ}
    (h : Cover U D f g) (hD : 1 ≤ D) (hP : Gauge P)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ t n, 0 ≤ g t n) (hX : (U : ℝ) ≤ X)
    (hb : ∀ t, (∑ n ∈ band U, P (g t n)) ≤ X) :
    (∑ n ∈ band U, P (f n)) ≤ (4 * D) ^ 12 * X := by
  obtain ⟨s, w, θ, hw, hs, hc⟩ := h
  let z (n : ℕ) := Real.sqrt (f n) / (4 * D)
  have hd := zero_lt_one.trans_le hD
  have h4 : 1 ≤ 4 * D := by linarith
  have he (n : ℕ) : 4 * D * z n = Real.sqrt (f n) :=
    mul_div_cancel₀ _ (by positivity)
  have hp (n : ℕ) (hn : n ∈ band U) : 4 * D * P (z n ^ 2) ≤
      2 * (D + ∑ i ∈ s, w i * P (g (θ i) n)) := by
    have h := hP.point hD hw hs (x := z n) (by unfold z; positivity)
      (fun i => Real.sqrt (g (θ i) n)) ((he n).le.trans (hc n hn))
    simpa only [Real.sq_sqrt (hg _ _)] using h
  have hz : (∑ n ∈ band U, P (z n ^ 2)) ≤ X := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * D)
    rw [mul_sum]
    refine (sum_le_sum hp).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, band_card, sum_comm]
    have ht : (∑ i ∈ s, ∑ n ∈ band U, w i * P (g (θ i) n)) ≤ D * X := by
      refine le_trans (b := ∑ i ∈ s, w i * X) (sum_le_sum fun i hi => ?_) ?_
      · rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hb _) (hw i hi)
      · rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hs ((Nat.cast_nonneg U).trans hX)
    linarith only [ht, mul_le_mul_of_nonneg_right hX hd.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (4 * D) ^ 12))
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  simpa only [he n, Real.sq_sqrt (hf n)] using hP.scale h4 (z n)

end Chan.Cubic.Exchange
