import CubicMomentDefs
import CubicDivisors
import CubicProduct

/-!
# Coefficients for the Gram and moment estimates

The same collected vector works at every frequency. Its squared norm grows
at most by an arbitrarily small power beyond the product length.
-/

noncomputable section
open Finset
namespace Chan.Cubic
open Transition

lemma dp_scale_rpow {C L : ℝ} (hC : 0 < C) (hL : 0 < L) {p : ℕ} (hp : 0 < p) (ε : ℝ) :
    (C ^ p * L ^ p) ^ (ε / (p : ℝ)) = C ^ ε * L ^ ε := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← mul_pow, ← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ hp'.ne',
    Real.mul_rpow hC.le hL.le]

lemma dp_lattice_card {x y : ℝ} (hy : 0 ≤ y) : ((lattice x y).card : ℝ) ≤ y := by
  rw [lattice, Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hy)

/-- A product interval of scale L^p costs at most L^(p+ε) in squared coefficients. -/
theorem dp_energy {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) {p q : ℕ} (hp : 0 < p)
    (hq : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ ∀ (L x : ℝ) (z : ℕ → ℂ), 0 < L →
      (∀ m ∈ lattice x (C ^ p * L ^ p), ‖z m‖ ≤ (m.divisors.card : ℝ) ^ q) →
      (∑ m ∈ lattice x (C ^ p * L ^ p), ‖z m‖ ^ 2) ≤ A * L ^ ε * L ^ p := by
  have hα : 0 < ε / (p : ℝ) := by positivity
  obtain ⟨D, hD, hd⟩ := divisor_pow_le hα (by positivity : 0 < q * 2)
  refine ⟨C ^ p * D * C ^ ε, by positivity, ?_⟩
  intro L x z hL hz
  calc
    _ ≤ ∑ _m ∈ lattice x (C ^ p * L ^ p), D * (C ^ ε * L ^ ε) := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hm0, _, hm'⟩ := dp_lattice_bounds hm
      have h := pow_le_pow_left₀ (norm_nonneg _) (hz m hm) 2
      rw [← pow_mul] at h
      rw [← dp_scale_rpow hC hL hp]
      exact (h.trans (hd m hm0)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hm' hα.le) hD.le)
    _ ≤ C ^ p * L ^ p * (D * (C ^ ε * L ^ ε)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (dp_lattice_card (by positivity)) (by positivity)
    _ = _ := by ring

/-- Collect the twisted polynomial before choosing a frequency. -/
theorem twist_power_coeff {c C L a b : ℝ} (hc : 0 < c) (box : LogBox c C L a b)
    (θ : ℝ) {p : ℕ} (hp : 0 < p) :
    ∃ z : ℕ → ℂ, (∀ m ∈ lattice (c ^ p * L ^ p) (C ^ p * L ^ p),
        ‖z m‖ ≤ (m.divisors.card : ℝ) ^ (p - 1)) ∧
      ∀ ξ r : ℝ, twist ξ θ r a b ^ p =
        ∑ m ∈ lattice (c ^ p * L ^ p) (C ^ p * L ^ p),
          z m * exponential (ξ * r * Real.log m) := by
  have hs : ∀ i ∈ lattice a b, c * L < i ∧ (i : ℝ) ≤ C * L := by
    intro i hi
    obtain ⟨_, hl, hu⟩ := dp_lattice_bounds hi
    exact ⟨box.lo.trans_lt hl, hu.trans box.hi⟩
  obtain ⟨z, hz, he⟩ := log_power_coeff (mul_pos hc box.scale) hs
    (w := fun i => exponential (θ * i)) (fun _ _ => (exp_norm _).le) (p - 1)
  rw [Nat.sub_add_cancel hp, mul_pow, mul_pow] at hz he
  refine ⟨z, hz, fun ξ r => ?_⟩
  rw [← he (ξ * r)]
  apply congrArg (fun x : ℂ => x ^ p)
  exact sum_congr rfl fun _ _ => by rw [exp_add, mul_comm]

/-- The fourth and sixth moments need at most two free divisor choices. -/
theorem twist_coeff {c C ε : ℝ} (hc : 0 < c) (hC : c ≤ C) (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) (hp' : p ≤ 3) :
    ∃ A : ℝ, 0 < A ∧ ∀ (L a b θ : ℝ), LogBox c C L a b →
      ∃ z : ℕ → ℂ,
        (∀ m ∈ lattice (c ^ p * L ^ p) (C ^ p * L ^ p),
          ‖z m‖ ≤ (m.divisors.card : ℝ) ^ 2) ∧
        (∑ m ∈ lattice (c ^ p * L ^ p) (C ^ p * L ^ p), ‖z m‖ ^ 2) ≤ A * L ^ ε * L ^ p ∧
        ∀ ξ r : ℝ, twist ξ θ r a b ^ p =
          ∑ m ∈ lattice (c ^ p * L ^ p) (C ^ p * L ^ p),
            z m * exponential (ξ * r * Real.log m) := by
  obtain ⟨A, hA, h⟩ := dp_energy (hc.trans_le hC) hε hp (by decide : 0 < 2)
  refine ⟨A, hA, ?_⟩
  intro L a b θ box
  obtain ⟨z, hz, he⟩ := twist_power_coeff hc box θ hp
  have hb : ∀ m ∈ lattice (c ^ p * L ^ p) (C ^ p * L ^ p),
      ‖z m‖ ≤ (m.divisors.card : ℝ) ^ 2 := by
    intro m hm
    have hm' := (dp_lattice_bounds hm).1
    have hd : 1 ≤ m.divisors.card := card_pos.mpr ⟨m, Nat.mem_divisors_self _ hm'.ne'⟩
    exact (hz m hm).trans (pow_le_pow_right₀ (by exact_mod_cast hd) (by omega))
  exact ⟨z, hb, h L _ z box.scale hb, he⟩

theorem gram_coeff {c C ξ ε : ℝ} (hc : 0 < c) (hC : c ≤ C) (hξ : 0 < ξ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (R L a b θ : ℝ), 1 ≤ L → L ≤ R → LogBox c C L a b →
      ∃ z : ℕ → ℂ,
        (∑ m ∈ lattice (c ^ 2 * L ^ 2) (C ^ 2 * L ^ 2), ‖z m‖ ^ 2) ≤ A * R ^ ε ∧
        ∀ n : ℕ, level ξ θ L a b n =
          ‖∑ m ∈ lattice (c ^ 2 * L ^ 2) (C ^ 2 * L ^ 2),
            z m * exponential (ξ * n * Real.log m)‖ := by
  -- Collection is valid at all real frequencies, including the positive ones used here.
  have _ := hξ
  obtain ⟨A, hA, h⟩ := twist_coeff hc hC hε (by decide : 0 < 2) (by decide)
  refine ⟨A, hA, ?_⟩
  intro R L a b θ _ hLR box
  obtain ⟨z, _, hz, he⟩ := h L a b θ box
  have hL := box.scale
  refine ⟨fun m => z m / (L : ℂ), ?_, ?_⟩
  · simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_pow, ← sum_div]
    exact ((div_le_iff₀ (by positivity : 0 < L ^ 2)).mpr hz).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hLR hε.le) hA.le)
  · intro n
    simp only [div_mul_eq_mul_div, ← sum_div, ← he, norm_div, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hL.le, level]

end Chan.Cubic
