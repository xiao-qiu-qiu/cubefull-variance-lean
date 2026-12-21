import CubicSpacing
import CubicPhase
import Mathlib.Algebra.BigOperators.Module

/-!
# Finite Fourier completion of moving cutoffs

The two reciprocal terms measure distance from the ends of the frequency
interval. They give one common majorant for every subinterval.
Both the interval and its weights may vary. Only the total variation and
the two endpoint values enter the coefficient bound.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chan.Cubic.Exchange
open Transition

def freq (M d : ℕ) : ℝ := (d : ℝ) / M

def weight (M d : ℕ) : ℝ :=
  (if d = 0 then 1 else 0) + |(0 : ℝ) - d|⁻¹ + |(M : ℝ) - d|⁻¹

lemma weight_nonneg (M d : ℕ) : 0 ≤ weight M d := by
  unfold weight
  split <;> positivity

lemma weight_sum {M : ℕ} (hM : 1 ≤ M) :
    (∑ d ∈ range M, weight M d) ≤ 5 * (1 + Real.log M) := by
  have hl := dir_gap_sum (range M) 0
  have hr := dir_gap_sum (range M) M
  rw [card_range, Nat.cast_zero] at hl
  rw [card_range] at hr
  unfold weight
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr hM)]
  linarith only [hl, hr, Real.log_nonneg (Nat.one_le_cast.mpr hM)]

private lemma exp_nat (k : ℕ) : exponential k = 1 := by
  simpa only [Int.cast_natCast] using Osc.exp_int (k : ℤ)

private lemma geom_zero {x : ℝ} (hx : 0 < x) (hx' : x < 1) (M : ℕ)
    (hperiod : exponential (M * x) = 1) :
    (∑ d ∈ range M, exponential (d * x)) = 0 := by
  let δ := min x (1 - x)
  have hδ : 0 < δ := lt_min hx (sub_pos.mpr hx')
  have hs : x ∈ Set.Icc δ (1 - δ) := ⟨min_le_left _ _, by
    linarith only [show δ ≤ 1 - x from min_le_right _ _]⟩
  let F (d : ℕ) := KusminLandau.kernel x * exponential (d * x)
  have hstep (d : ℕ) : exponential (d * x) = F (d+1) - F d := by
    unfold F
    rw [show ((d+1:ℕ) : ℝ) * x = x + d * x by push_cast; ring, exp_add, ← mul_assoc,
      KusminLandau.kernel_mul_exp hδ hs]
    ring
  rw [sum_congr rfl (fun d _ => hstep d), sum_range_sub]
  have h0 : exponential 0 = 1 := by simpa only [Nat.cast_zero] using exp_nat 0
  simp only [F, hperiod, Nat.cast_zero, zero_mul, h0, sub_self]

private lemma orthogonal_lt {M i j : ℕ} (h : i < j) (hj : j < M) :
    (∑ d ∈ range M, exponential (freq M d * ((j : ℝ) - i))) = 0 := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have h1 : (0 : ℝ) < (j : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr h)
  have h2 : ((j : ℝ) - i) / M < 1 := by
    rw [div_lt_iff₀ hm, one_mul]
    exact (sub_le_self _ (by positivity)).trans_lt (Nat.cast_lt.mpr hj)
  simp only [freq, div_mul_eq_mul_div, mul_div_assoc]
  apply geom_zero (div_pos h1 hm) h2
  rw [mul_div_cancel₀ _ hm.ne', sub_eq_add_neg, exp_add, exp_neg, exp_nat, exp_nat,
    map_one, one_mul]

lemma orthogonal {M i j : ℕ} (hi : i < M) (hj : j < M) :
    (∑ d ∈ range M, exponential (freq M d * ((j : ℝ) - i))) =
      if j = i then (M : ℂ) else 0 := by
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_right h.ne']
    exact orthogonal_lt h hj
  · subst j
    have h0 : exponential 0 = 1 := by simpa only [Nat.cast_zero] using exp_nat 0
    simp [h0]
  · rw [ite_eq_right h.ne]
    have he := congrArg (starRingEnd ℂ) (orthogonal_lt h hi)
    rw [map_sum, map_zero] at he
    simpa only [← exp_neg, ← mul_neg, neg_sub] using he

/-- Each Fourier mode of every initial segment has the same bound. -/
lemma partial_wave {M d k : ℕ} (hd : d ∈ range M) (hk : k ≤ M) :
    ‖∑ j ∈ range k, exponential (-(freq M d * j))‖ ≤ M * weight M d := by
  have hdm := mem_range.mp hd
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hd' : (d : ℝ) < M := by exact_mod_cast hdm
  by_cases h : d = 0
  · subst d
    refine (norm_sum_le _ _).trans ?_
    simp only [exp_norm, sum_const, card_range, nsmul_eq_mul, mul_one]
    apply (Nat.cast_le.mpr hk).trans
    apply le_mul_of_one_le_right hm.le
    unfold weight
    rw [ite_eq_left rfl]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have hdiff := sub_pos.mpr hd'
  have hbound (x : ℝ) (hx : 0 < x) (hu : x ≤ 1/2) :
      ‖∑ j ∈ range k, exponential (j * x)‖ ≤ x⁻¹ := by
    simpa only [zero_add, abs_of_pos hx] using
      dir_geom hx.ne' (by rw [abs_of_pos hx]; exact hu) 0 k
  unfold weight
  rw [ite_eq_right h, zero_add, zero_sub, abs_neg, abs_of_pos hd0, abs_of_pos hdiff, mul_add]
  rcases le_total (freq M d) (1 / 2) with hl | hl
  · have hh := hbound (freq M d) (div_pos hd0 hm) hl
    simp only [exp_neg, ← map_sum, Complex.norm_conj, mul_comm (freq M d)]
    apply hh.trans
    rw [freq, inv_div, div_eq_mul_inv]
    exact le_add_of_nonneg_right (by positivity)
  · have he (j : ℕ) : exponential (-(freq M d * j)) =
        exponential (j * (((M : ℝ) - d) / M)) := by
      rw [show (j : ℝ) * (((M : ℝ) - d) / M) = j + -(freq M d * j) by
        unfold freq; field_simp; ring, exp_add, exp_nat, one_mul]
    have hh : ((M : ℝ) - d) / M ≤ 1 / 2 := by
      rw [sub_div, div_self hm.ne']
      unfold freq at hl
      linarith only [hl]
    simp_rw [he]
    apply (hbound _ (div_pos hdiff hm) hh).trans
    rw [inv_div, div_eq_mul_inv]
    exact le_add_of_nonneg_left (by positivity)

end Chan.Cubic.Exchange

namespace Chan.Cubic.Exchange
open Transition

def variation (w : ℕ → ℂ) (l r : ℕ) : ℝ :=
  ‖w r‖ + ‖w (l + 1)‖ + ∑ i ∈ Ioc l (r - 1), ‖w (i + 1) - w i‖

lemma variation_antitone {l r : ℕ} (hl : l < r) {v : ℕ → ℝ}
    (hv : ∀ i ∈ Ioc l r, 0 ≤ v i)
    (hm : ∀ i ∈ Ioc l (r-1), v (i+1) ≤ v i) :
    variation (fun i => (v i : ℂ)) l r = 2 * v (l+1) := by
  have hdiff (i : ℕ) (hi : i ∈ Ioc l (r-1)) :
      ‖(v (i + 1) : ℂ) - v i‖ = (-v (i+1)) - (-v i) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (hm i hi))]
    ring
  unfold variation
  rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hv r (mem_Ioc.mpr ⟨hl, le_rfl⟩)),
    Real.norm_of_nonneg (hv _ (mem_Ioc.mpr ⟨Nat.lt_succ_self _, hl⟩)), sum_congr rfl hdiff,
    ← Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ r),
    sum_Ico_sub (fun i => -v i) (m := l + 1) hl]
  ring

def coefficient (M l r : ℕ) (w : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ i ∈ Ioc l r, w i * exponential (-(freq M d * i))

/-- The unnormalized Fourier coefficient is at most M times the common envelope. -/
lemma coefficient_le {M l r d : ℕ} (hd : d ∈ range M) (hr : r < M)
    (w : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B) (hv : l < r → variation w l r ≤ B) :
    ‖coefficient M l r w d‖ ≤ B * (M * weight M d) := by
  have hw := weight_nonneg M d
  by_cases hl : l < r
  · let z (i : ℕ) := exponential (-(freq M d * i))
    let F (k : ℕ) := ∑ i ∈ range k, z i
    have hf (k : ℕ) (hk : k ≤ M) : ‖F k‖ ≤ M * weight M d := partial_wave hd hk
    have hg (u : ℂ) (k : ℕ) (hk : k ≤ M) :
        ‖u * F k‖ ≤ ‖u‖ * (M * weight M d) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf k hk) (norm_nonneg _)
    have hparts : coefficient M l r w d = w r * F (r+1) - w (l+1) * F (l+1) -
        ∑ i ∈ Ioc l (r-1), (w (i+1) - w i) * F (i+1) := by
      simpa only [coefficient, F, z, smul_eq_mul] using sum_Ioc_by_parts w z hl
    rw [hparts]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hv hl) (by positivity))
    rw [variation, add_mul, add_mul, sum_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hg _ _ hr) (hg _ _ (by omega)))) ?_)
    refine norm_sum_le_of_le _ fun i hi => hg _ _ ?_
    obtain ⟨_, hi⟩ := mem_Ioc.mp hi
    omega
  · rw [coefficient, Ioc_eq_empty_of_le (le_of_not_gt hl), sum_empty, norm_zero]
    positivity

private lemma fourier_at {M : ℕ} {s : Finset ℕ} (hs : ∀ i ∈ s, i < M)
    (f : ℕ → ℂ) {i : ℕ} (hi : i ∈ s) :
    (∑ d ∈ range M, exponential (-(freq M d * i)) *
      ∑ j ∈ s, f j * exponential (freq M d * j)) = M * f i := by
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ j ∈ s, f j * ∑ d ∈ range M, exponential (freq M d * ((j : ℝ) - i)) := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sub, sub_eq_add_neg, exp_add]
      ring
    _ = ∑ j ∈ s, if j = i then (M : ℂ) * f j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [orthogonal (hs i hi) (hs j hj), mul_ite, mul_zero, mul_comm]
    _ = _ := by rw [sum_ite_eq', ite_eq_left hi]

theorem fourier_identity {M l r : ℕ} {s : Finset ℕ} (hs : ∀ i ∈ s, i < M)
    (ht : Ioc l r ⊆ s) (w f : ℕ → ℂ) :
    (∑ d ∈ range M, coefficient M l r w d * ∑ j ∈ s, f j * exponential (freq M d * j)) =
      M * ∑ i ∈ Ioc l r, w i * f i := by
  simp only [coefficient, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_assoc, ← mul_sum]
  rw [fourier_at hs f (ht hi), mul_left_comm]

/-- Uniform control by the absolute values of a fixed list of twists. -/
theorem fourier_bound {M l r : ℕ} (hM : 1 ≤ M) {s : Finset ℕ}
    (hs : ∀ i ∈ s, i < M) (ht : Ioc l r ⊆ s) (w f : ℕ → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hv : l < r → variation w l r ≤ B) :
    ‖∑ i ∈ Ioc l r, w i * f i‖ ≤
      ∑ d ∈ range M, B * weight M d * ‖∑ j ∈ s, f j * exponential (freq M d * j)‖ := by
  by_cases hl : l < r
  · have hr := hs r (ht (mem_Ioc.mpr ⟨hl, le_rfl⟩))
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hM : (0 : ℝ) < M)
    rw [← Complex.norm_natCast, ← norm_mul, ← fourier_identity hs ht, mul_sum]
    refine norm_sum_le_of_le _ fun d hd => ?_
    rw [norm_mul, Complex.norm_natCast, ← mul_assoc, mul_left_comm (M : ℝ) B]
    exact mul_le_mul_of_nonneg_right (coefficient_le hd hr w hB hv) (norm_nonneg _)
  · rw [Ioc_eq_empty_of_le (le_of_not_gt hl), sum_empty, norm_zero]
    exact sum_nonneg fun d _ => mul_nonneg (mul_nonneg hB (weight_nonneg M d)) (norm_nonneg _)

end Chan.Cubic.Exchange
