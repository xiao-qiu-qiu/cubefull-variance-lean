import CubicMeanSquare
import CubicLogSpacing

/-!
# Fourth and sixth moments of the twisted logarithmic sum

First apply the finite quadratic estimate to the product interval. The
coefficient energy and the harmonic row loss each consume half the allowed
exponent. This gives the normalized moment at any fixed positive order
whose product phases fit inside a half-unit interval.
-/

noncomputable section
open Finset
namespace Chan.Cubic
open Transition

/-- Quadratic estimate for arbitrary coefficients on the product interval. -/
theorem dir_log_mean_square {c C ξ ε : ℝ} {p : ℕ}
    (hc : 0 < c) (hC : c ≤ C) (hξ : 0 < ξ) (hp : 0 < p)
    (hsmall : (p : ℝ) * ξ * Real.log (C / c) ≤ 1 / 2) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) (u L : ℝ) (z : ℕ → ℂ), 1 ≤ L →
      (∑ n ∈ range N, ‖∑ m ∈ lattice (c ^ p * L ^ p) (C ^ p * L ^ p),
          z m * exponential ((u + n) * (ξ * Real.log m))‖ ^ 2) ≤
        D * L ^ ε * ((N : ℝ) + L ^ p) *
          ∑ m ∈ lattice (c ^ p * L ^ p) (C ^ p * L ^ p), ‖z m‖ ^ 2 := by
  have hC' := hc.trans_le hC
  obtain ⟨D, hD, hcost⟩ := dir_spacing_cost hC' hξ hε hp
  refine ⟨D, hD, ?_⟩
  intro N u L z hL
  have hL' := zero_lt_one.trans_le hL
  let s := lattice (c ^ p * L ^ p) (C ^ p * L ^ p)
  let ρ := ξ / (C ^ p * L ^ p)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hsep (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) :
      ρ * |(i : ℝ) - j| ≤ |ξ * Real.log i - ξ * Real.log j| := by
    obtain ⟨hi0, _, hi'⟩ := dp_lattice_bounds hi
    obtain ⟨hj0, _, hj'⟩ := dp_lattice_bounds hj
    exact dir_log_sep hξ (Nat.cast_pos.mpr hi0) (Nat.cast_pos.mpr hj0) hi' hj'
  have hspan := dir_log_span hc hC' hL' hξ hsmall
  refine (dir_mean_square (ν := fun i => ξ * Real.log i) hρ hsep hspan z u N).trans ?_
  exact mul_le_mul_of_nonneg_right
    (hcost N s.card L hL (dp_lattice_card (by positivity))) (by positivity)

/-- Any fixed positive moment order, bounded weights, and a real translate of a segment. -/
theorem dir_moment_range {c C ξ δ : ℝ} {p : ℕ}
    (hc : 0 < c) (hC : c ≤ C) (hξ : 0 < ξ) (hp : 0 < p)
    (hsmall : (p : ℝ) * ξ * Real.log (C / c) ≤ 1 / 2) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (u L : ℝ) (s : Finset ℕ) (w : ℕ → ℂ),
      1 ≤ L → (∀ i ∈ s, c * L < i ∧ (i : ℝ) ≤ C * L) → (∀ i ∈ s, ‖w i‖ ≤ 1) →
      (∑ n ∈ range N, (‖∑ i ∈ s, w i * exponential (ξ * (u + n) * Real.log i)‖ ^ 2 / L) ^ p)
        ≤ K * L ^ δ * ((N : ℝ) + L ^ p) := by
  have hε := half_pos hδ
  obtain ⟨D, hD, hmean⟩ := dir_log_mean_square hc hC hξ hp hsmall hε
  obtain ⟨A, hA, hsum⟩ := dp_energy (hc.trans_le hC) hε hp hp
  refine ⟨D * A, mul_pos hD hA, ?_⟩
  intro N u L s w hL hs hw
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨z, hz, he⟩ := log_power_coeff (mul_pos hc hL') hs hw (p - 1)
  rw [Nat.sub_add_cancel hp, mul_pow, mul_pow] at hz he
  have hen : (∑ m ∈ lattice (c ^ p * L ^ p) (C ^ p * L ^ p), ‖z m‖ ^ 2) ≤
      A * L ^ (δ / 2) * L ^ p := by
    apply hsum L _ z hL'
    intro m hm
    have hm' := (dp_lattice_bounds hm).1
    have hd : 1 ≤ m.divisors.card := card_pos.mpr ⟨m, Nat.mem_divisors_self _ hm'.ne'⟩
    exact (hz m hm).trans
      (pow_le_pow_right₀ (by exact_mod_cast hd) (Nat.sub_le p 1))
  calc
    _ = (∑ n ∈ range N, ‖∑ m ∈ lattice (c ^ p * L ^ p) (C ^ p * L ^ p),
          z m * exponential ((u + n) * (ξ * Real.log m))‖ ^ 2) / L ^ p := by
      rw [sum_div]
      refine sum_congr rfl fun n _ => ?_
      rw [div_pow, ← pow_mul, Nat.mul_comm 2 p, pow_mul, ← norm_pow, he]
      simp_rw [mul_comm ξ (u + n), mul_assoc (u + n) ξ]
    _ ≤ _ := by
      apply (div_le_iff₀ (pow_pos hL' p)).mpr
      refine ((hmean N u L z hL).trans (mul_le_mul_of_nonneg_left hen (by positivity))).trans_eq ?_
      have heps := Real.rpow_add hL' (δ / 2) (δ / 2)
      rw [add_halves] at heps
      rw [heps]
      ring

/-- The estimate with the band and the normalization used by the three axes. -/
theorem dir_moment_fixed {c C ξ δ : ℝ} {p : ℕ}
    (hc : 0 < c) (hC : c ≤ C) (hξ : 0 < ξ) (hp : 0 < p)
    (hsmall : (p : ℝ) * ξ * Real.log (C / c) ≤ 1 / 2) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (U : ℕ) (L a b θ : ℝ), 1 ≤ L → LogBox c C L a b →
      (∑ n ∈ band U, (level ξ θ L a b n) ^ p) ≤ K * L ^ δ * ((U : ℝ) + L ^ p) := by
  obtain ⟨K, hK, h⟩ := dir_moment_range hc hC hξ hp hsmall hδ
  refine ⟨K, hK, ?_⟩
  intro U L a b θ hL box
  have hs (i : ℕ) (hi : i ∈ lattice a b) : c * L < i ∧ (i : ℝ) ≤ C * L := by
    obtain ⟨_, hl, hu⟩ := dp_lattice_bounds hi
    exact ⟨box.lo.trans_lt hl, hu.trans box.hi⟩
  let w (i : ℕ) := exponential (θ * i)
  have ht (n : ℕ) : twist ξ θ (↑(U + n) : ℝ) a b =
      ∑ i ∈ lattice a b, w i * exponential (ξ * ((U : ℝ) + n) * Real.log i) := by
    unfold twist w
    rw [Nat.cast_add]
    exact sum_congr rfl fun _ _ => by rw [exp_add, mul_comm]
  rw [band, sum_Ico_eq_sum_range, show 2 * U - U = U by omega]
  simp only [level, ht]
  exact h U U L (lattice a b) w hL hs (fun _ _ => (exp_norm _).le)

/-- The fourth and sixth moments, with one constant uniform in the order. -/
theorem dir_moment {c C ξ δ : ℝ} (hc : 0 < c) (hC : c ≤ C) (hξ : 0 < ξ)
    (hsmall : 3 * ξ * Real.log (C / c) ≤ 1 / 4) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (U : ℕ) (R L a b θ : ℝ), 1 ≤ U → (U : ℝ) ≤ R →
      1 ≤ L → L ≤ R → LogBox c C L a b →
      ∀ p : ℕ, p = 2 ∨ p = 3 →
        (∑ n ∈ band U, (level ξ θ L a b n) ^ p) ≤ K * R ^ δ * ((U : ℝ) + L ^ p) := by
  have h₂ : ((2 : ℕ) : ℝ) * ξ * Real.log (C / c) ≤ 1 / 2 := by
    push_cast
    linarith only [hsmall]
  have h₃ : ((3 : ℕ) : ℝ) * ξ * Real.log (C / c) ≤ 1 / 2 := by
    push_cast
    linarith only [hsmall]
  obtain ⟨K₂, hk₂, hb₂⟩ := dir_moment_fixed hc hC hξ (by decide : 0 < 2) h₂ hδ
  obtain ⟨K₃, hk₃, hb₃⟩ := dir_moment_fixed hc hC hξ (by decide : 0 < 3) h₃ hδ
  refine ⟨max K₂ K₃, hk₂.trans_le (le_max_left _ _), ?_⟩
  intro U R L a b θ _ _ hL hLR box p hp
  have hK : (∑ n ∈ band U, (level ξ θ L a b n) ^ p) ≤
      max K₂ K₃ * L ^ δ * ((U : ℝ) + L ^ p) := by
    rcases hp with rfl | rfl
    · exact (hb₂ U L a b θ hL box).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
    · exact (hb₃ U L a b θ hL box).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
  exact hK.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow box.scale.le hLR hδ.le) (by positivity)) (by positivity))

end Chan.Cubic
