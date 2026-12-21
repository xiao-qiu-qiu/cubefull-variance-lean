import CubicTransfer
import CubicLogIntegral
import CubicGramCoeff
import CubicLow

/-! Elementary comparison on the original scale and the pointwise ranges. -/

noncomputable section
open Finset MeasureTheory
namespace Chan.Cubic.Exchange
open Transition

lemma sum_int_lattice {a b : ℝ} (ha : 0 ≤ a) (F : ℤ → ℂ) :
    (∑ n ∈ Ioc ⌊a⌋ ⌊b⌋, F n) = ∑ n ∈ lattice a b, F n := by
  have hp (k : ℤ) (hk : k ∈ Ioc ⌊a⌋ ⌊b⌋) : 0 ≤ k :=
    (Int.floor_nonneg.mpr ha).trans (mem_Ioc.mp hk).1.le
  refine sum_bij' (fun k _ => k.toNat) (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hk
    have he : (k.toNat : ℝ) = (k : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hp _ hk)]
    exact mem_Ioc.mpr ⟨(Nat.floor_lt ha).mpr (by rw [he]; exact Int.floor_lt.mp h1),
      Nat.le_floor (by rw [he]; exact Int.le_floor.mp h2)⟩
  · intro n hn
    obtain ⟨_, h1, h2⟩ := dp_lattice_bounds hn
    exact mem_Ioc.mpr ⟨Int.floor_lt.mpr (by simpa using h1), Int.le_floor.mpr (by simpa using h2)⟩
  · exact fun k hk => Int.toNat_of_nonneg (hp k hk)
  · exact fun n _ => Int.toNat_natCast n
  · exact fun k hk => congrArg F (Int.toNat_of_nonneg (hp k hk)).symm

lemma log_deriv (v : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t => -v * Real.log t) (-v / x) x := by
  rw [div_eq_mul_inv]
  exact (Real.hasDerivAt_log hx).const_mul _

lemma slope_deriv (v : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t => -v / t) (v / x ^ 2) x := by
  simp only [div_eq_mul_inv]
  convert ((hasDerivAt_id' x).inv hx).const_mul (-v) using 1
  ring

lemma sqrt_level {L : ℝ} (_hL : 0 < L) (ξ θ a b : ℝ) (n : ℕ) :
    Real.sqrt (level ξ θ L a b n) = ‖twist ξ θ n a b‖ / Real.sqrt L := by
  rw [level, Real.sqrt_div (by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma sqrt_levelD {L : ℝ} (hL : 1 ≤ L) (ξ a b : ℝ) (n : ℕ) :
    Real.sqrt (levelD ξ L a b n) = ‖remSum ξ n a b‖ / Real.sqrt L := by
  rw [levelD, mass, min_eq_right (Real.sqrt_le_self_iff.mpr (Or.inr hL)), Real.sqrt_sq (by positivity)]

lemma box_left {L a b : ℝ} (box : LogBox (1/16) 16 L a b) : 0 < a :=
  (mul_pos (by norm_num : (0 : ℝ) < 1/16) box.scale).trans_le box.lo

lemma band_size {U n : ℕ} (hu : 1 ≤ U) (hn : n ∈ band U) :
    1 ≤ (U : ℝ) ∧ (U : ℝ) ≤ n ∧ (n : ℝ) < 2 * U := by
  obtain ⟨h1, h2⟩ := band_mem.mp hn
  exact ⟨by exact_mod_cast hu, by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma integral_error {U n : ℕ} {ξ L a b : ℝ} (hξ : 0 < ξ) (hu : 1 ≤ U)
    (hn : n ∈ band U) (hl : L ≤ U) (box : LogBox (1/16) 16 L a b) :
    ‖remSum ξ n a b‖ ≤ ‖dir ξ n a b‖ + 32 / ξ := by
  obtain ⟨h1, h2, _⟩ := band_size hu hn
  have hn' := zero_lt_one.trans_le (h1.trans h2)
  refine (norm_sub_le _ _).trans (add_le_add le_rfl
    ((log_integral (box_left box) box.span (mul_pos hξ hn')).trans ?_))
  rw [div_le_iff₀ (by positivity), ← mul_assoc, div_mul_cancel₀ _ hξ.ne']
  linarith only [box.span, box.hi, hl, h2]

lemma original_cover {U : ℕ} {ξ L a b : ℝ} (hξ : 0 < ξ) (hu : 1 ≤ U)
    (hL : 1 ≤ L) (hl : L ≤ U) (box : LogBox (1/16) 16 L a b) :
    Cover U (1 + 32 / ξ) (levelD ξ L a b) (fun θ => level ξ θ L a b) := by
  refine ⟨{0}, fun _ => 1, fun _ => 0, fun _ _ => zero_le_one,
    by simp only [sum_singleton]; exact le_add_of_nonneg_right (by positivity), ?_⟩
  intro n hn
  rw [sqrt_levelD hL, sum_singleton, one_mul, sqrt_level box.scale]
  simp only [twist, zero_mul, add_zero]
  refine (div_le_div_of_nonneg_right (integral_error hξ hu hn hl box)
    (Real.sqrt_nonneg _)).trans ?_
  rw [add_div, add_comm]
  exact add_le_add ((div_le_self (by positivity) (Real.one_le_sqrt.mpr hL)).trans
    (le_add_of_nonneg_left zero_le_one)) le_rfl

lemma small_flat {ξ L a b : ℝ} (box : LogBox (1/16) 16 L a b) (hl : L ≤ 1) (n : ℕ) :
    levelD ξ L a b n ≤ 32 ^ 2 := by
  have hp := box.scale
  have ha := box_left box
  have hb := ha.trans_le box.span
  have hm : mass L = L := min_eq_left (Real.le_sqrt hp.le hp.le |>.mpr (by nlinarith))
  rw [levelD, hm]
  refine pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).mpr ?_) 2
  have hd : ‖dir ξ n a b‖ ≤ b := by
    refine (norm_sum_le _ _).trans ?_
    simp only [exp_norm, sum_const, nsmul_eq_mul, mul_one]
    exact dp_lattice_card hb.le
  have hi := Osc.phase_trivial (fun x => ξ * n * Real.log x) box.span
  rw [intervalIntegral.integral_of_le box.span] at hi
  exact (norm_sub_le _ _).trans ((add_le_add hd hi).trans (by linarith [box.hi]))

/-- The whole region L ≥ U lies in the first half-strip for these three axes. -/
theorem large_flat {ξ : ℝ} (hξ : 0 < ξ) (hsmall : ξ ≤ 1/128) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (U : ℕ) (L a b : ℝ), 1 ≤ U → (U : ℝ) ≤ L →
      LogBox (1/16) 16 L a b → ∀ n ∈ band U, levelD ξ L a b n ≤ B := by
  obtain ⟨C, hC, hc⟩ := low_frequency_const
  refine ⟨1 + C ^ 2, le_add_of_nonneg_right (sq_nonneg _), ?_⟩
  intro U L a b hu hul box n hn
  obtain ⟨hu', hnu, hn'⟩ := band_size hu hn
  have hp := zero_lt_one.trans_le (hu'.trans hnu)
  have ha := box_left box
  have hx (x : ℝ) (h : x ∈ Set.Icc a b) : 0 < x := ha.trans_le h.1
  let v := ξ * n
  have hv : 0 < v := mul_pos hξ hp
  have hstrip (x : ℝ) (h : x ∈ Set.Icc a b) : |-v / x| ≤ 1/2 := by
    rw [abs_div, abs_neg, abs_of_pos hv, abs_of_pos (hx x h), div_le_iff₀ (hx x h)]
    unfold v
    linarith only [mul_le_mul_of_nonneg_right hsmall hp.le, hn', hul, box.lo, h.1, hp]
  have h := hc a b (fun x => -v * Real.log x) (fun x => -v / x) (fun x => v / x ^ 2)
    box.span (fun x hx' => log_deriv v (hx x hx').ne')
    (fun x hx' => slope_deriv v (hx x hx').ne') (fun _ _ => by positivity)
    hstrip (-1) (Or.inr rfl)
  rw [sum_int_lattice ha.le, intervalIntegral.integral_of_le box.span] at h
  simp only [Int.cast_natCast, neg_mul, one_mul, neg_neg] at h
  have hd : ‖remSum ξ n a b‖ ≤ C := h
  have hl := hu'.trans hul
  have hm : mass L = Real.sqrt L := min_eq_right (Real.sqrt_le_self_iff.mpr (Or.inr hl))
  rw [levelD, hm]
  exact (pow_le_pow_left₀ (by positivity)
    ((div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr hl)).trans hd) 2).trans
    (le_add_of_nonneg_left zero_le_one)

end Chan.Cubic.Exchange
