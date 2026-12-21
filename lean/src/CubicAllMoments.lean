import CubicAxisBounds
import CubicLogCurve
import CubicFixedTwist

/-!
# The single-axis moment theorem

Complete the reciprocal-weighted dual sum to the same interval for all
frequencies. Its fixed twists have uniform short moment bounds.
-/

noncomputable section
open Finset
namespace Chan.Cubic.Exchange
open Transition

lemma complete_dual {U n : ℕ} {ξ L a b : ℝ} (hξ : 0 < ξ) (hs : ξ ≤ 1/128)
    (hu : 1 ≤ U) (hn : n ∈ band U) (hL : 1 ≤ L) (box : LogBox (1/16) 16 L a b) :
    let K := (U : ℝ) / L
    ‖dualSum a b (ξ * n)‖ / Real.sqrt L ≤
      ∑ d ∈ range U, (64 / ξ * weight U d) *
        Real.sqrt (level ξ (freq U d) K (ξ / 16 * K) (32 * ξ * K) n) := by
  let v := ξ * n
  let K := (U : ℝ) / L
  let x := ξ / 16 * K
  let y := 32 * ξ * K
  let w (i : ℕ) : ℂ := amplitude v i
  let B := (64 / ξ) * Real.sqrt L / Real.sqrt K
  have hp := box.scale
  have hk : 0 < K := by unfold K; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hx : 0 < x := by unfold x; positivity
  obtain ⟨hlo, hhi⟩ := dual_interval hξ hu hn box
  have hy : y < U := dual_size hs hu hL
  have ht : lattice (v / b) (v / a) ⊆ lattice x y := by
    intro i hi
    obtain ⟨_, hi1, hi2⟩ := dp_lattice_bounds hi
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hx.le).mpr (hlo.trans_lt hi1), Nat.le_floor (hi2.trans hhi)⟩
  have hsize (i : ℕ) (hi : i ∈ lattice x y) : i < U :=
    Nat.cast_lt.mp ((dp_lattice_bounds hi).2.2.trans_lt hy)
  have hv : ⌊v/b⌋₊ < ⌊v/a⌋₊ → variation w ⌊v/b⌋₊ ⌊v/a⌋₊ ≤ B := by
    intro hl
    have hm (i : ℕ) (hi : i ∈ Ioc ⌊v/b⌋₊ (⌊v/a⌋₊ - 1)) :
        amplitude v (i+1) ≤ amplitude v i := by
      have hi' : 0 < i := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Nat.cast_pos.mpr hi')
        (Nat.cast_le.mpr (Nat.le_succ i))
    have hvar := variation_antitone hl (v := amplitude v) (fun _ _ => by unfold amplitude; positivity) hm
    have hfirst : ⌊v/b⌋₊ + 1 ∈ lattice (v/b) (v/a) :=
      mem_Ioc.mpr ⟨Nat.lt_succ_self _, hl⟩
    have h := amplitude_bound hξ hs hu hn hp (K := K) rfl (dp_lattice_bounds (ht hfirst)).2.1
    unfold w
    rw [hvar]
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold B; ring)
  have h := fixed_twist hu hsize ht w hB hv ξ n
  refine (div_le_div_of_nonneg_right h (Real.sqrt_nonneg L)).trans ?_
  rw [sum_div]
  refine le_of_eq (sum_congr rfl fun d _ => ?_)
  change B * weight U d * ‖twist ξ (freq U d) n x y‖ / Real.sqrt L =
    64 / ξ * weight U d * Real.sqrt (level ξ (freq U d) K x y n)
  rw [sqrt_level hk]
  unfold B
  field_simp

end Chan.Cubic.Exchange

namespace Chan.Cubic
open Transition
namespace Exchange

private lemma width_bound {L ξ v : ℝ} (hL : 1 ≤ L) (hξ : 0 < ξ) (hv : ξ * L ≤ v) :
    1 + 1 / Real.sqrt (curvature v L) ≤ (1 + 16 / Real.sqrt ξ) * Real.sqrt L := by
  have hp := zero_lt_one.trans_le hL
  have hv' := (mul_pos hξ hp).trans_le hv
  rw [curvature, Real.sqrt_div hv'.le, Real.sqrt_sq (by positivity), one_div_div, add_mul, one_mul]
  refine add_le_add (Real.one_le_sqrt.mpr hL) ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < Real.sqrt (ξ * L))
    (Real.sqrt_le_sqrt hv)).trans_eq ?_
  rw [Real.sqrt_mul hξ.le, div_eq_iff (by positivity)]
  calc
    _ = 16 * (Real.sqrt L * Real.sqrt L) := by rw [Real.mul_self_sqrt hp.le]
    _ = _ := by field_simp

private lemma log_bound {ξ L a b : ℝ} {U n : ℕ}
    (hξ : 0 < ξ) (hs : ξ ≤ 1/128) (hu : 1 ≤ U) (hn : n ∈ band U)
    (hL : 1 ≤ L) (hl : L ≤ U) (box : LogBox (1/16) 16 L a b) :
    let v := ξ * n
    1 + Real.log (2 + |slope v (-b)| + |slope v (-a)| + curvature v L + L) ≤
      1 + Real.log (8 * U) := by
  have ha := box_left box
  have hb := ha.trans_le box.span
  have hp := box.scale
  obtain ⟨hu', hnu, hn'⟩ := band_size hu hn
  have hv : 0 < ξ * n := mul_pos hξ (zero_lt_one.trans_le (hu'.trans hnu))
  have hpa := (dual_interval hξ hu hn box).2.trans (dual_size hs hu hL).le
  have hpb := (div_le_div_of_nonneg_left hv.le ha box.span).trans hpa
  have hq : curvature (ξ * n) L ≤ U :=
    (div_le_self hv.le (one_le_pow₀ (by linarith : 1 ≤ 16 * L) (n := 2))).trans
      (by linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n), hn', hu'])
  dsimp only [slope]
  rw [neg_div_neg_eq, neg_div_neg_eq, abs_of_pos (div_pos hv hb), abs_of_pos (div_pos hv ha)]
  exact add_le_add le_rfl (Real.log_le_log (by unfold curvature; positivity)
    (by linarith only [hpa, hpb, hq, hl, hu']))

/-- Reflection gives the exact dual interval (ξ n/b, ξ n/a]. -/
theorem transform_log {ξ : ℝ} (hξ : 0 < ξ) (hs : ξ ≤ 1/128) :
    ∃ A : ℝ, 0 < A ∧ ∀ (U : ℕ) (L a b : ℝ), 1 ≤ U → 1 ≤ L → L ≤ U →
      LogBox (1/16) 16 L a b → ∀ n ∈ band U,
        Real.sqrt (levelD ξ L a b n) ≤
          A * (1 + Real.log (8 * U)) + ‖dualSum a b (ξ * n)‖ / Real.sqrt L := by
  obtain ⟨C, hC, ht⟩ := stationary_transform (param ξ)
  let T := C * (1 + 16 / Real.sqrt ξ)
  have hT : 0 < T := by unfold T; positivity
  refine ⟨T + 2 + 32 / ξ, by positivity, ?_⟩
  intro U L a b hu hL hl box n hn
  let v := ξ * n
  let Q := 1 + Real.log (8 * U)
  have hp := box.scale
  obtain ⟨hu', hnu, _⟩ := band_size hu hn
  have hq : 1 ≤ Q := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hq' := zero_lt_one.trans_le hq
  have hv : 0 < v := mul_pos hξ (zero_lt_one.trans_le (hu'.trans hnu))
  have hlow : ξ * L ≤ v := mul_le_mul_of_nonneg_left (hl.trans hnu) hξ.le
  have hc := reflected_curve hξ hL box hlow
  have h := ht _ _ _ _ _ _ _ hc 1 (Or.inl rfl)
  simp only [one_mul] at h
  have hdiff : ‖∑ k ∈ Ioc ⌊-b⌋ ⌊-a⌋, exponential (phase v k)‖ -
      ‖∑ k ∈ Ioc ⌊slope v (-b)⌋ ⌊slope v (-a)⌋, saddle a b v k‖ ≤
      C * (1 + 1 / Real.sqrt (curvature v L)) *
        (1 + Real.log (2 + |slope v (-b)| + |slope v (-a)| + curvature v L + L)) :=
    (norm_sub_norm_le _ _).trans h
  rw [norm_saddle hv box hc] at hdiff
  have hlog := log_bound hξ hs hu hn hL hl box
  have hwidth := width_bound hL hξ hlow
  have hr : ‖∑ k ∈ Ioc ⌊-b⌋ ⌊-a⌋, exponential (phase v k)‖ - ‖dualSum a b v‖ ≤
      T * Q * Real.sqrt L := by
    refine hdiff.trans ?_
    refine le_trans ?_ (le_of_eq (show C * ((1 + 16 / Real.sqrt ξ) * Real.sqrt L) * Q =
      T * Q * Real.sqrt L by unfold T; ring))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hwidth hC.le) hlog
      (le_trans zero_le_one (le_add_of_nonneg_right (Real.log_nonneg (by
        have := hc.hlam
        linarith [abs_nonneg (slope v (-b)), abs_nonneg (slope v (-a))])))) (by positivity)
  have hd := reflected (b := b) (box_left box).le ξ n
  have hi := integral_error hξ hu hn hl box
  have he : 1 ≤ Q * Real.sqrt L := one_le_mul_of_one_le_of_one_le hq (Real.one_le_sqrt.mpr hL)
  have he' := le_mul_of_one_le_right (by positivity : 0 ≤ 2 + 32 / ξ) he
  rw [sqrt_levelD hL, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  change ‖remSum ξ n a b‖ ≤ (T + 2 + 32 / ξ) * Q * Real.sqrt L + ‖dualSum a b v‖
  change ‖dir ξ n a b‖ ≤ ‖∑ k ∈ Ioc ⌊-b⌋ ⌊-a⌋, exponential (phase v k)‖ + 2 at hd
  linarith only [hr, hd, hi, he']

theorem dual_cover (ξ : ℝ) (hξ : 0 < ξ) (hs : ξ ≤ 1/128) : DualCover ξ := by
  obtain ⟨A, hA, ht⟩ := transform_log hξ hs
  let D := 1 + A + 64 / ξ * 5
  have hB : 0 < 64 / ξ := by positivity
  refine ⟨D, by unfold D; linarith, ?_⟩
  intro U L a b hu hL hl box
  have hu' := small_le hu
  have hl8 : Real.log U ≤ Real.log (8 * U) :=
    Real.log_le_log (zero_lt_one.trans_le hu') (by linarith)
  have hp := Real.log_nonneg hu'
  have hq : 0 ≤ 1 + Real.log (8 * U) := by linarith
  refine ⟨range U, fun d => 64 / ξ * weight U d, freq U,
    fun d _ => mul_nonneg hB.le (weight_nonneg U d), ?_, ?_⟩
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (weight_sum hu) hB.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (by unfold D; linarith) (by linarith) (by linarith) (by unfold D; positivity)
  · intro n hn
    exact (ht U L a b hu hL hl box n hn).trans (add_le_add
      (mul_le_mul_of_nonneg_right (by unfold D; linarith) hq) (complete_dual hξ hs hu hn hL box))

end Exchange

/-- The three single-axis moment estimates from the short twisted eighth moment. -/
theorem all_moments (h8 : ShortEighth) : AllMoments :=
  Exchange.all_of_dual h8 Exchange.dual_cover

end Chan.Cubic
