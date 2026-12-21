import CubicSmallDefs
import CubicCount
import CubicSmallTotal
import CubicSmallRemainder

/-!
# Second moment of the actual small-base sum

The geometric estimate on the reciprocal frequency gaps is the sole
additional input. Both endpoints of the real interval are arbitrary
subject to T ≤ L ≤ 2T, and the diagonal keeps its exact length factor.
-/

noncomputable section
open MeasureTheory

namespace Chan.Cubic

open SmallWindow

/-- The error before applying the geometric bound. -/
theorem small_second_error {T H L : ℝ} {S : Finset Base}
    (hs : Short T H) (hL : T ≤ L) (hu : L ≤ 2*T) (hS : Dominant T H S ∨ Minor T H S) :
    |(∫ t in Set.Ioc T L, (part H S t)^2) / T -
      ((L-T)/T) * (∑ i ∈ S, F (H / base i))| ≤
      4 * crossWeight T (harmonics T H) S + 2416 / (T/H) ^ ((1 : ℝ)/16) := by
  obtain ⟨r, s⟩ := scale hs hS
  have hr := zero_lt_one.trans_le s.hr
  have he : (T/H) ^ ((1 : ℝ)/16) = r := by
    rw [s.time, ← Real.rpow_natCast_mul hr.le]
    norm_num
  rw [he]
  refine (abs_sub_le _ _ _).trans ((add_le_add (transfer s hL hu)
    (polynomial_bound s hL hu)).trans_eq ?_)
  ring

/-- Single-segment Fourier estimate for either collection of small bases. -/
theorem small_second {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T H L : ℝ) (S : Finset Base),
      Short T H → T ≤ L → L ≤ 2*T → (Dominant T H S ∨ Minor T H S) →
      crossWeight T (harmonics T H) S ≤ K * H ^ ((3 : ℝ)/4) / (T/H) ^ ((1 : ℝ)/400) →
      |(∫ t in Set.Ioc T L, (part H S t)^2) / T -
        ((L-T)/T) * (∑ i ∈ S, F (H / base i))| ≤
        C * H ^ ((3 : ℝ)/4) / (T/H) ^ ((1 : ℝ)/800) := by
  refine ⟨4*K + 2416, by positivity, ?_⟩
  intro T H L S hs hL hu hS hcross
  have hH := zero_lt_one.trans_le hs.hh
  have hJ := (one_le_div hH).mpr hs.ht
  have hJ0 := zero_lt_one.trans_le hJ
  have hc : crossWeight T (harmonics T H) S ≤
      K * H ^ ((3 : ℝ)/4) / (T/H) ^ ((1 : ℝ)/800) :=
    hcross.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)))
  have he : 2416 / (T/H) ^ ((1 : ℝ)/16) ≤
      2416 * H ^ ((3 : ℝ)/4) / (T/H) ^ ((1 : ℝ)/800) :=
    div_le_div₀ (by positivity)
      (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hs.hh (by norm_num)))
      (by positivity) (Real.rpow_le_rpow_of_exponent_le hJ (by norm_num))
  refine (small_second_error hs hL hu hS).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4)) he).trans_eq ?_)
  ring

end Chan.Cubic
