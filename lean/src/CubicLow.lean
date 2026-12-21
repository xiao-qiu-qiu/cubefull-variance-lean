import CubicFirst
import CubicSample
import Mathlib.Analysis.PSeries

/-! # The sum minus its integral for a phase of small slope -/

noncomputable section
open Set MeasureTheory Chan.Transition
open scoped ComplexConjugate Real
namespace Chan.Cubic
namespace Osc

variable {a b : ℝ} {f p q : ℝ → ℝ} {N : ℕ} {k : ℤ}

def boundary (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ freq N, (wt N k : ℂ) * edge k x

private lemma boundary_int (N : ℕ) (n : ℤ) : boundary N n = 0 := by
  have h : boundary N n = -boundary N n := by
    rw [boundary, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ => -i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [freq, Finset.mem_Icc] at hi ⊢
      omega
    · intro i _ j _ h
      exact neg_injective h
    · intro j hj
      refine ⟨-j, ?_, neg_neg _⟩
      rw [freq, Finset.mem_Icc] at hj ⊢
      omega
    intro i _
    have he (j : ℤ) : exponential (-(j:ℝ) * n) = 1 := by
      rw [← Int.cast_neg, ← Int.cast_mul, exp_int]
    simp only [edge, he]
    simp [wt, div_neg]
  exact neg_eq_self.mp h.symm

lemma zero_mem (N : ℕ) : (0 : ℤ) ∈ freq N := by simp [freq]

private lemma boundary_norm (hN : 0 < N) (x : ℝ) : ‖boundary N x‖ ≤ 2 := by
  let y : ℝ := ⌊x⌋
  have hx : |x-y| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]
  have hs := ker_short hN (g := fun _ => 1) (fun _ => norm_one) hx
  rw [ker_integral hN continuous_const] at hs
  simp only [one_mul] at hs
  have he : (∑ j ∈ freq N, (wt N j : ℂ) * ∫ t in y..x, exponential (-(j:ℝ)*t)) =
      (↑(x-y):ℂ) + (boundary N x - boundary N y) := by
    rw [boundary, boundary, ← Finset.sum_sub_distrib]
    have hsum : (↑(x-y):ℂ) = ∑ j ∈ freq N, if j = 0 then (↑(x-y):ℂ) else 0 := by
      simp [zero_mem]
    rw [hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = 0
    · simp [hj, wt, edge, exponential, Complex.real_smul]
    rw [ite_eq_right hj, zero_add, edge_integral hj, mul_sub]
  rw [he, show boundary N y = 0 from boundary_int N _, sub_zero] at hs
  have hh := norm_sub_le ((↑(x-y):ℂ) + boundary N x) (↑(x-y):ℂ)
  rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at hh
  linarith

lemma shift_deriv (hf : ∀ x ∈ Icc a b, HasDerivAt f (p x) x) (k : ℤ) :
    ∀ x ∈ Icc a b, HasDerivAt (fun t => f t - k * t) (p x - k) x := by
  intro x hx
  simpa using! (hf x hx).sub ((hasDerivAt_id' x).const_mul (k:ℝ))

private lemma reciprocal {u : ℝ} (hu : |u| ≤ 1/2) (hk : k ≠ 0) :
    u - k ≠ 0 ∧ |(u - k : ℝ)⁻¹ - (-(k:ℝ))⁻¹| ≤ 1 / (k:ℝ)^2 := by
  have hk1 : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hk2 : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hu' : |(k:ℝ)|/2 ≤ |u-k| := by
    have ht := abs_sub_abs_le_abs_sub (k:ℝ) u
    rw [abs_sub_comm (k:ℝ) u] at ht
    linarith
  have hn : 0 < |u-k| := by linarith
  refine ⟨abs_pos.mp hn, ?_⟩
  have he : (u - k : ℝ)⁻¹ - (-(k:ℝ))⁻¹ = u / ((u-k)*k) := by
    have hd := abs_pos.mp hn
    field_simp
    ring
  rw [he, abs_div, abs_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (1/2) * (k:ℝ)^2 := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    _ = |(k:ℝ)| / 2 * |(k:ℝ)| := by rw [← sq_abs (k:ℝ)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu' (abs_nonneg _)

/-- Extract the endpoint term at the unshifted frequency, leaving a summable error. -/
private lemma low_mode (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (p x) x)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (q x) x)
    (hq : ∀ x ∈ Icc a b, 0 ≤ q x) (hs : ∀ x ∈ Icc a b, |p x| ≤ 1/2) (hk : k ≠ 0) :
    ‖mode a b f k - (exponential (f b) * edge k b - exponential (f a) * edge k a)‖ ≤
      4 * (1 / (k:ℝ)^2) := by
  let c := (-(k:ℝ))⁻¹
  let P := fun x => p x - k
  let V := fun x => exponential (f x - k*x) * (c:ℂ) / tau
  let w := fun x => (P x)⁻¹ - c
  have h := corrected hab (p := P) (shift_deriv hf k) V w (fun x => -(P x)⁻¹) (by
    intro x hx
    have hn : P x ≠ 0 := (reciprocal (hs x hx) hk).1
    have hi := ((hp x hx).sub_const (k:ℝ)).inv hn
    refine ⟨P x * c, _, _, ?_, hi.sub_const c, hi.neg, ?_, ?_⟩
    · have hd := ((exp_deriv (shift_deriv hf k x hx)).mul_const (c:ℂ)).div_const tau
      convert hd using 1
      unfold P
      push_cast
      have ht := tau_ne
      field_simp
    · unfold w
      rw [mul_sub, mul_inv_cancel₀ hn]
      ring
    exact (abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hq x hx)) (sq_nonneg _))).le)
  have hv (x : ℝ) : V x = exponential (f x) * edge k x := by
    unfold V edge c
    rw [sub_eq_add_neg, exp_add, ← neg_mul, Complex.ofReal_inv]
    ring
  rw [hv, hv] at h
  have hb : |w b| ≤ 1 / (k:ℝ)^2 := (reciprocal (hs b (right_mem_Icc.mpr hab)) hk).2
  have ha : |w a| ≤ 1 / (k:ℝ)^2 := (reciprocal (hs a (left_mem_Icc.mpr hab)) hk).2
  apply h.trans
  have h1 := le_abs_self (w a)
  have h2 := neg_le_abs (w b)
  unfold w at *
  linarith only [ha,hb,h1,h2]

def lowConstant := 4*π + 6 + 4*(∑' k : ℤ, 1 / (k:ℝ)^2)

lemma low_pos : 0 < lowConstant := by
  unfold lowConstant
  have h : 0 ≤ ∑' k : ℤ, 1 / (k:ℝ)^2 := tsum_nonneg fun _ => by positivity
  positivity

lemma low_estimate (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (p x) x)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (q x) x)
    (hq : ∀ x ∈ Icc a b, 0 ≤ q x) (hs : ∀ x ∈ Icc a b, |p x| ≤ 1/2) :
    ‖(∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, exponential (f n)) -
      (∫ x in a..b, exponential (f x))‖ ≤ lowConstant := by
  let R := 2 + (b-a)
  let N := cut R
  have hR : 2 ≤ R := by unfold R; linarith
  have hN := cut_pos hR
  have hm := sample hR hab (by unfold R; linarith) hf (fun x hx => (hs x hx).trans (by linarith))
  let J := ∫ x in a..b, exponential (f x)
  let B (t : ℝ) := exponential (f t) * boundary N t
  let A (k : ℤ) := (wt N k : ℂ) * mode a b f k
  let D (k : ℤ) := (if k = 0 then J else 0) + (wt N k : ℂ) *
    (exponential (f b) * edge k b - exponential (f a) * edge k a)
  have hd : ∑ k ∈ freq N, D k = J + (B b - B a) := by
    unfold D B boundary
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (zero_mem N),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hbound : ‖(∑ k ∈ freq N, A k) - (J + (B b - B a))‖ ≤
      4 * (∑' k : ℤ, 1 / (k:ℝ)^2) := by
    rw [← hd, ← Finset.sum_sub_distrib]
    have ht := Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (ht.sum_le_tsum (freq N) (by intros; positivity)) (by norm_num : (0:ℝ) ≤ 4)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    by_cases hz : k = 0
    · simp [hz,A,D,mode,edge,J,wt]
    obtain ⟨hw,hw'⟩ := wt_mem hN hk
    unfold A D
    rw [ite_eq_right hz, zero_add, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans (low_mode hab hf hp hq hs hz)
  have hb (x : ℝ) : ‖B x‖ ≤ 2 := by
    unfold B
    rw [norm_mul, Fresnel.phase_norm, one_mul]
    exact boundary_norm hN x
  have hbb : ‖(J + (B b - B a)) - J‖ ≤ 4 := by
    rw [add_sub_cancel_left]
    exact (norm_sub_le _ _).trans ((add_le_add (hb b) (hb a)).trans_eq (by norm_num))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ k ∈ freq N, A k) _).trans
    ((add_le_add hm ((norm_sub_le_norm_sub_add_norm_sub _ (J + (B b - B a)) _).trans
      (add_le_add hbound hbb))).trans_eq (by unfold lowConstant; ring))

end Osc
open Osc

theorem low_frequency_const :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ) (f p q : ℝ → ℝ), a ≤ b →
      (∀ x ∈ Set.Icc a b, HasDerivAt f (p x) x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt p (q x) x) →
      (∀ x ∈ Set.Icc a b, 0 ≤ q x) →
      (∀ x ∈ Set.Icc a b, |p x| ≤ 1 / 2) →
      ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖(∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, exponential (s * f n)) -
        (∫ x in a..b, exponential (s * f x))‖ ≤ C := by
  refine ⟨lowConstant, low_pos, ?_⟩
  intro a b f p q hab hf hp hq hs s h
  have he := low_estimate hab hf hp hq hs
  rcases h with rfl | rfl
  · simpa only [one_mul] using he
  simp only [neg_one_mul, exp_neg, ← map_sum, intervalIntegral, integral_conj, ← map_sub,
    Complex.norm_conj]
  exact he

theorem low_frequency :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ) (f p q : ℝ → ℝ), a ≤ b →
      (∀ x ∈ Set.Icc a b, HasDerivAt f (p x) x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt p (q x) x) →
      (∀ x ∈ Set.Icc a b, 0 ≤ q x) →
      (∀ x ∈ Set.Icc a b, |p x| ≤ 1 / 2) →
      ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖(∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, exponential (s * f n)) -
        (∫ x in a..b, exponential (s * f x))‖ ≤ C * (1 + Real.log (2 + (b - a))) := by
  obtain ⟨C,hC,h⟩ := low_frequency_const
  refine ⟨C,hC,?_⟩
  intro a b f p q hab hf hp hq hs s hsign
  exact (h a b f p q hab hf hp hq hs s hsign).trans
    (le_mul_of_one_le_right hC.le (le_add_of_nonneg_right
      (Real.log_nonneg (by linarith))))

end Chan.Cubic
