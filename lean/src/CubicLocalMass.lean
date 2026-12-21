import CubicPulse
import CubicLocalAvg
import CubicGramCoeff

/-!
# A triangular local average of the twisted logarithmic sum

The distance between the intervals at n and n+h is controlled by
log(1+h/n). Grouping the off-diagonal terms by positive differences
recovers precisely the triangular cutoff in the local fourth moment.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chan.Cubic.Average
open Transition

private lemma separate_diagonal (s : Finset ℕ) (F : ℕ → ℕ → ℝ)
    (hs : ∀ i j, F i j = F j i) :
    (∑ i ∈ s, ∑ j ∈ s, F i j) =
      (∑ i ∈ s, F i i) + 2 * ∑ i ∈ s, ∑ j ∈ s, if j < i then F i j else 0 := by
  let A (i j : ℕ) := if j < i then F i j else 0
  have he (i j : ℕ) : F i j = (if i = j then F i j else 0) + A i j + A j i := by
    unfold A
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt, hs i j]
    · simp
    · simp [h, h.ne', h.not_gt]
  have hd : (∑ i ∈ s, ∑ j ∈ s, if i = j then F i j else 0) = ∑ i ∈ s, F i i :=
    sum_congr rfl fun i hi => sum_ite_eq_of_mem s i (F i) hi
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ((if i = j then F i j else 0) + A i j + A j i) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    _ = _ := by
      have ht : (∑ i ∈ s, ∑ j ∈ s, A j i) = ∑ i ∈ s, ∑ j ∈ s, A i j := sum_comm
      simp only [sum_add_distrib, hd, ht]
      rw [add_assoc, ← two_mul]

private lemma positive_shifts (a b : ℝ) (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ lattice a b, ∑ j ∈ lattice a b, if j < i then F i j else 0) =
      ∑ h ∈ Icc 1 ⌊b⌋₊, ∑ n ∈ lattice a (b - h), F (n + h) n := by
  rw [sum_comm]
  calc
    _ = ∑ n ∈ lattice a b, ∑ h ∈ Icc 1 ⌊b⌋₊,
        if n ∈ lattice a (b - h) then F (n + h) n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter, ← sum_filter]
      symm
      have hn' := mem_Ioc.mp hn
      refine sum_bij (fun h _ => n + h) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro h hh
        simp only [mem_filter, mem_Icc, lattice, mem_Ioc, Nat.floor_sub_natCast] at hh ⊢
        omega
      · intro h _ k _ he
        exact Nat.add_left_cancel he
      · intro i hi
        simp only [mem_filter, lattice, mem_Ioc] at hi
        refine ⟨i - n, ?_, by omega⟩
        simp only [mem_filter, mem_Icc, lattice, mem_Ioc, Nat.floor_sub_natCast]
        omega
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      have hs : lattice a (b - h) ⊆ lattice a b := by
        intro n hn
        simp only [lattice, mem_Ioc, Nat.floor_sub_natCast] at hn ⊢
        omega
      rw [← sum_filter, filter_mem_eq_of_subset hs]

private def offset (ξ a : ℝ) (n : ℕ) : ℝ := ξ * (Real.log n - Real.log a)

private def phase (ξ θ r : ℝ) (n : ℕ) : ℂ :=
  exponential (ξ * r * Real.log n + θ * n)

private lemma log_shift {n : ℕ} (hn : 0 < n) (h : ℕ) :
    Real.log (1 + (h : ℝ) / n) = Real.log ((n + h : ℕ) : ℝ) - Real.log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_div (by positivity) hn'.ne', Nat.cast_add, add_div, div_self hn'.ne']

private lemma shifted_overlap {G ξ : ℝ} (hG : 0 < G) (hξ : 0 < ξ)
    (a : ℝ) {n : ℕ} (hn : 0 < n) (h : ℕ) :
    overlap (1 / (4 * G)) (offset ξ a (n + h)) (offset ξ a n) =
      1 / (4 * G) * triangle G ξ h n := by
  have he : offset ξ a (n + h) - offset ξ a n = ξ * Real.log (1 + (h : ℝ) / n) := by
    rw [log_shift hn]
    unfold offset
    ring
  have hw : offset ξ a n ≤ offset ξ a (n + h) := by
    rw [← sub_nonneg, he]
    exact mul_nonneg hξ.le (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  rw [overlap, min_eq_right (add_le_add_left hw _), max_eq_left hw,
    triangle, mul_max_of_nonneg _ _ (by positivity), mul_zero, max_comm]
  congr 1
  rw [show 4 * G * ξ * Real.log (1 + (h : ℝ) / n) =
    4 * G * (offset ξ a (n + h) - offset ξ a n) by rw [he]; ring]
  field_simp
  ring

private lemma phase_product (ξ θ r : ℝ) {n : ℕ} (hn : 0 < n) (h : ℕ) :
    phase ξ θ r (n + h) * conj (phase ξ θ r n) =
      exponential (θ * h) * exponential (ξ * r * Real.log (1 + (h : ℝ) / n)) := by
  rw [phase, phase, ← exp_neg, ← exp_add, ← exp_add, log_shift hn]
  congr 1
  push_cast
  ring

private lemma upper_triangle {U : ℕ} (hG : 0 < smoothWidth U) {ξ L : ℝ}
    (hξ : 0 < ξ) (hL : 0 < L) (θ a b : ℝ) (r : ℕ) :
    (∑ h ∈ Icc 1 ⌊b⌋₊, ∑ n ∈ lattice a (b - h),
      overlap (1 / (4 * smoothWidth U)) (offset ξ a (n + h)) (offset ξ a n) *
        (phase ξ θ r (n + h) * conj (phase ξ θ r n)).re) =
      1 / (4 * smoothWidth U) * (L * (localError U ξ θ L a b r).re) := by
  have he : (L : ℂ) * localError U ξ θ L a b r =
      ∑ h ∈ Icc 1 ⌊b⌋₊, exponential (θ * h) * shortRow (smoothWidth U) ξ a b h r := by
    rw [localError, mul_div_cancel₀ _ (by exact_mod_cast hL.ne')]
  rw [← Complex.re_ofReal_mul, he]
  simp only [shortRow, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun h _ => sum_congr rfl fun n hn => ?_
  have hn' := (dp_lattice_bounds hn).1
  rw [shifted_overlap hG hξ a hn' h, phase_product ξ θ r hn' h, mul_assoc,
    mul_left_comm (exponential _) (↑(triangle _ _ _ _) : ℂ), Complex.re_ofReal_mul]

private lemma energy_eq {U : ℕ} (hG : 0 < smoothWidth U) {ξ L : ℝ}
    (hξ : 0 < ξ) (hL : 0 < L) (θ a b : ℝ) (r : ℕ) :
    (∑ i ∈ lattice a b, ∑ j ∈ lattice a b,
      overlap (1 / (4 * smoothWidth U)) (offset ξ a i) (offset ξ a j) *
        (phase ξ θ r i * conj (phase ξ θ r j)).re) =
      1 / (4 * smoothWidth U) *
        ((lattice a b).card + 2 * L * (localError U ξ θ L a b r).re) := by
  let d := 1 / (4 * smoothWidth U)
  let F (i j : ℕ) := overlap d (offset ξ a i) (offset ξ a j) *
    (phase ξ θ r i * conj (phase ξ θ r j)).re
  have hd : 0 ≤ d := by unfold d; positivity
  have hsym (i j : ℕ) : F i j = F j i := by
    unfold F overlap
    rw [min_comm, max_comm (offset ξ a i) (offset ξ a j)]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hdiag (i : ℕ) : F i i = d := by
    unfold F overlap
    rw [min_self, max_self, add_sub_cancel_left, max_eq_left hd, Complex.mul_conj',
      phase, exp_norm]
    simp
  have hoff : (∑ h ∈ Icc 1 ⌊b⌋₊, ∑ n ∈ lattice a (b - h), F (n + h) n) =
      d * (L * (localError U ξ θ L a b r).re) := upper_triangle hG hξ hL θ a b r
  change (∑ i ∈ lattice a b, ∑ j ∈ lattice a b, F i j) = d * _
  rw [separate_diagonal _ _ hsym, positive_shifts, hoff]
  simp_rw [hdiag]
  rw [sum_const, nsmul_eq_mul]
  ring

private lemma phase_norm (ξ θ a b : ℝ) (r m : ℕ) :
    ‖∑ n ∈ lattice a b, phase ξ θ r n * exponential (((m : ℝ) - r) * offset ξ a n)‖ =
      ‖twist ξ θ m a b‖ := by
  have he : (∑ n ∈ lattice a b, phase ξ θ r n * exponential (((m : ℝ) - r) * offset ξ a n)) =
      twist ξ θ m a b * exponential (-((m : ℝ) - r) * ξ * Real.log a) := by
    rw [twist, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [phase, offset, ← exp_add, ← exp_add]
    congr 1
    ring
  rw [he, norm_mul, exp_norm, mul_one]

private lemma offsets_inside {U : ℕ} {c C ξ L a b : ℝ} (hG : 1 ≤ smoothWidth U)
    (hc : 0 < c) (hξ : 0 < ξ) (hsmall : 3 * ξ * Real.log (C / c) ≤ 1 / 4)
    (box : LogBox c C L a b) (n : ℕ) (hn : n ∈ lattice a b) :
    0 ≤ offset ξ a n ∧ offset ξ a n + 1 / (4 * smoothWidth U) ≤ 1 := by
  have hL := box.scale
  have ha := (mul_pos hc hL).trans_le box.lo
  obtain ⟨hn', hn₁, hn₂⟩ := dp_lattice_bounds hn
  have hC : 0 < C := pos_of_mul_pos_left (ha.trans_le (box.span.trans box.hi)) hL.le
  have hl := Real.log_le_log (mul_pos hc hL) box.lo
  have hu := Real.log_le_log (show (0 : ℝ) < n by exact_mod_cast hn') (hn₂.trans box.hi)
  rw [Real.log_mul hc.ne' hL.ne'] at hl
  rw [Real.log_mul hC.ne' hL.ne'] at hu
  rw [Real.log_div hC.ne' hc.ne'] at hsmall
  have hd : 1 / (4 * smoothWidth U) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold offset
  exact ⟨mul_nonneg hξ.le (sub_nonneg.mpr (Real.log_le_log ha hn₁.le)),
    by linarith only [hd, hsmall, mul_le_mul_of_nonneg_left hl hξ.le,
      mul_le_mul_of_nonneg_left hu hξ.le]⟩

/-- Local square average on any set of frequencies within half a width of the center. -/
theorem level_mass {U : ℕ} {c C ξ L a b : ℝ} (hG : 1 ≤ smoothWidth U)
    (hc : 0 < c) (hξ : 0 < ξ) (hsmall : 3 * ξ * Real.log (C / c) ≤ 1 / 4)
    (box : LogBox c C L a b) (θ : ℝ) (r : ℕ) (s : Finset ℕ)
    (hs : ∀ m ∈ s, |(m : ℝ) - r| ≤ smoothWidth U / 2) :
    (∑ m ∈ s, level ξ θ L a b m) ≤
      16 * (C + 2) * smoothWidth U * (1 + ‖localError U ξ θ L a b r‖) := by
  have hg := zero_lt_one.trans_le hG
  have hL := box.scale
  have ha := (mul_pos hc hL).trans_le box.lo
  have hb := ha.trans_le box.span
  have hC := pos_of_mul_pos_left (hb.trans_le box.hi) hL.le
  have hd : 0 < 1 / (4 * smoothWidth U) := by positivity
  have hdist (m : ℕ) (hm : m ∈ s) : |(m : ℝ) - r| * (1 / (4 * smoothWidth U)) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_right (hs m hm) hd.le).trans_eq (by field_simp; ring)
  have h := pulse_bessel (lattice a b) s (offset ξ a) (phase ξ θ r) (d := 1 / (4 * smoothWidth U))
    (offsets_inside hG hc hξ hsmall box) hd.le r hdist
  simp_rw [phase_norm ξ θ a b r] at h
  rw [← sum_mul, energy_eq hg hξ hL] at h
  have hcard : ((lattice a b).card : ℝ) ≤ C * L := (dp_lattice_card hb.le).trans box.hi
  have he := Complex.re_le_norm (localError U ξ θ L a b r)
  have hmass : (lattice a b).card + 2 * L * (localError U ξ θ L a b r).re ≤
      (C + 2) * L * (1 + ‖localError U ξ θ L a b r‖) := by
    linarith only [hcard, mul_le_mul_of_nonneg_left he hL.le, hL,
      mul_nonneg (mul_pos hC hL).le (norm_nonneg (localError U ξ θ L a b r))]
  simp only [level, ← sum_div]
  apply (div_le_iff₀ hL).mpr
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (half_pos hd))).mp
  refine h.trans ((mul_le_mul_of_nonneg_left hmass hd.le).trans_eq ?_)
  field_simp
  ring

end Chan.Cubic.Average
