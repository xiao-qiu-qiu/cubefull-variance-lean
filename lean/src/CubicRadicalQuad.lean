import CubicRadicalSum
import CubicRadicalKernel

/-!
# Expansion of the radical fourth moment

The coefficient vectors may depend on the frequency. Bound each quadruple
by Abel summation before adding the reciprocal gaps.
-/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chan.Cubic.Radical
open Chan.Transition

def lead (ξ : ℝ) (p : Quad) := 2 * Real.sqrt ξ * sqrtGap p

private def cube (m : ℕ) : ℝ := m * Real.sqrt m

def correction (ξ : ℝ) (p : Quad) :=
  (cube p.1.1 + cube p.1.2 - cube p.2.1 - cube p.2.2) / (12 * Real.sqrt ξ)

private lemma phase_identity (ξ : ℝ) (n : ℕ) (p : Quad) :
    phase (lead ξ p) (correction ξ p) n =
      radicalPhase ξ p.1.1 n + radicalPhase ξ p.1.2 n -
        (radicalPhase ξ p.2.1 n + radicalPhase ξ p.2.2 n) := by
  unfold phase lead correction cube sqrtGap radicalPhase
  ring

private lemma expand (ξ M : ℝ) (z : ℕ → ℕ → ℂ) (n : ℕ) :
    ((‖radicalWave ξ M z n‖ ^ 4 : ℝ) : ℂ) =
      ∑ p ∈ tuples M, coeff z p n * exponential (phase (lead ξ p) (correction ξ p) n) := by
  let f (m : ℕ) := z m n * exponential (radicalPhase ξ m n)
  have hp : radicalWave ξ M z n ^ 2 =
      ∑ i ∈ radicalIndices M ×ˢ radicalIndices M, f i.1 * f i.2 := by
    rw [sq, radicalWave, sum_mul_sum, sum_product]
  rw [show ‖radicalWave ξ M z n‖ ^ 4 = ‖radicalWave ξ M z n ^ 2‖ ^ 2 by rw [norm_pow]; ring,
    Complex.ofReal_pow, ← Complex.mul_conj', hp, map_sum, sum_mul_sum, tuples,
    sum_product (radicalIndices M ×ˢ radicalIndices M) (radicalIndices M ×ˢ radicalIndices M)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [phase_identity, sub_eq_add_neg, exp_add, exp_neg, exp_add, exp_add]
  simp only [coeff, f, map_mul]
  ring

lemma reduce (ξ M : ℝ) (z : ℕ → ℕ → ℂ) (U : ℕ) :
    (∑ n ∈ wideBand U, ‖radicalWave ξ M z n‖ ^ 4) ≤
      ∑ p ∈ tuples M, ‖∑ n ∈ wideBand U,
        coeff z p n * exponential (phase (lead ξ p) (correction ξ p) n)‖ := by
  calc
    _ = ‖((∑ n ∈ wideBand U, ‖radicalWave ξ M z n‖ ^ 4 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ _ := by
      simp_rw [Complex.ofReal_sum, expand]
      rw [sum_comm]
      exact norm_sum_le _ _

variable {ξ K M t B : ℝ} {p : Quad} {U : ℕ} {z : ℕ → ℕ → ℂ}

private lemma sizes (hK : 1 ≤ K) (ht : 1 ≤ t) (hM0 : 0 < M) (hM : M ≤ K * t ^ 10)
    {m : ℕ} (hm : m ∈ radicalIndices M) :
    Real.sqrt m ≤ 2 * K * t ^ 5 ∧ cube m ≤ 4 * K ^ 2 * t ^ 15 := by
  have hK' := zero_lt_one.trans_le hK
  have ht' := zero_lt_one.trans_le ht
  have hm' : (m : ℝ) ≤ 2 * (K * t ^ 10) :=
    (SqrtSpacing.bounds hM0 hm).2.trans (mul_le_mul_of_nonneg_left hM (by norm_num))
  have hs : Real.sqrt m ≤ 2 * K * t ^ 5 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, hm'.trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_right
      (show 2 * K ≤ 4 * K ^ 2 by nlinarith) (pow_pos ht' 10).le]
  exact ⟨hs, (mul_le_mul hm' hs (by positivity) (by positivity)).trans_eq (by ring)⟩

private lemma signed_bound {a b c d H : ℝ} (ha : a ∈ Set.Icc 0 H)
    (hb : b ∈ Set.Icc 0 H) (hc : c ∈ Set.Icc 0 H) (hd : d ∈ Set.Icc 0 H) :
    |a + b - c - d| ≤ 4 * H := by
  rw [abs_le]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]

private def param (ξ K : ℝ) :=
  1 + 16 * Real.sqrt ξ * K + 16 * K ^ 2 / (12 * Real.sqrt ξ)

private lemma param_one (hξ : 0 < ξ) (hK : 1 ≤ K) : 1 ≤ param ξ K := by
  have hK' := zero_lt_one.trans_le hK
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 16 * Real.sqrt ξ * K)).trans
    (le_add_of_nonneg_right (by positivity))

private lemma parameters (hξ : 0 < ξ) (hK : 1 ≤ K) (ht : 1 ≤ t)
    (hM0 : 0 < M) (hM : M ≤ K * t ^ 10) (hp : p ∈ tuples M) :
    |lead ξ p| ≤ param ξ K * t ^ 5 ∧ |correction ξ p| ≤ param ξ K * t ^ 15 := by
  have ht' := zero_lt_one.trans_le ht
  have hK' := zero_lt_one.trans_le hK
  obtain ⟨hl, hr⟩ := mem_product.mp hp
  obtain ⟨hi, hj⟩ := mem_product.mp hl
  obtain ⟨hk, hn⟩ := mem_product.mp hr
  have hs (m : ℕ) (hm : m ∈ radicalIndices M) : Real.sqrt m ∈ Set.Icc 0 (2 * K * t ^ 5) :=
    ⟨Real.sqrt_nonneg _, (sizes hK ht hM0 hM hm).1⟩
  have hc (m : ℕ) (hm : m ∈ radicalIndices M) : cube m ∈ Set.Icc 0 (4 * K ^ 2 * t ^ 15) :=
    ⟨by unfold cube; positivity, (sizes hK ht hM0 hM hm).2⟩
  have ha : 16 * Real.sqrt ξ * K ≤ param ξ K :=
    (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  have hd : 16 * K ^ 2 / (12 * Real.sqrt ξ) ≤ param ξ K := le_add_of_nonneg_left (by positivity)
  constructor
  · rw [lead, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sqrt ξ)]
    refine (mul_le_mul_of_nonneg_left
      (signed_bound (hs _ hi) (hs _ hj) (hs _ hk) (hs _ hn)) (by positivity)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ha (pow_pos ht' 5).le)
  · rw [correction, abs_div, abs_of_pos (by positivity : 0 < 12 * Real.sqrt ξ)]
    refine (div_le_div_of_nonneg_right
      (signed_bound (hc _ hi) (hc _ hj) (hc _ hk) (hc _ hn)) (by positivity)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hd (pow_pos ht' 15).le)

private def cost (ξ K : ℝ) :=
  (1 + 1 / (2 * Real.sqrt ξ)) * phaseCost (param ξ K)

private lemma cost_pos (hξ : 0 < ξ) (hK : 1 ≤ K) : 0 < cost ξ K :=
  mul_pos (by positivity) (phaseCost_pos (param_one hξ hK))

private lemma prefix_bound (hξ : 0 < ξ) (hK : 1 ≤ K) (ht : 1 ≤ t)
    (hM0 : 0 < M) (hM : M ≤ K * t ^ 10) (hp : p ∈ tuples M) {a b : ℕ}
    (ha : t ^ 22 / 2 ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 3 * t ^ 22) :
    ‖∑ n ∈ Icc a b, exponential (phase (lead ξ p) (correction ξ p) n)‖ ≤
      cost ξ K * t ^ 22 * decay t p := by
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨hA, hD⟩ := parameters hξ hK ht hM0 hM hp
  have hs := phase_sum ht (param_one hξ hK) hA hD ha hb
  have hscale : 1 + |sqrtGap p| * t ^ 9 ≤
      (1 + 1 / (2 * Real.sqrt ξ)) * (1 + |lead ξ p| * t ^ 9) := by
    have he : |sqrtGap p| * t ^ 9 = (1 / (2 * Real.sqrt ξ)) * (|lead ξ p| * t ^ 9) := by
      rw [lead, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sqrt ξ)]
      field_simp
    rw [he]
    linarith only [show 0 ≤ |lead ξ p| * t ^ 9 by positivity,
      show 0 ≤ 1 / (2 * Real.sqrt ξ) by positivity]
  rw [decay, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm _ (1 + _)]
  refine (mul_le_mul_of_nonneg_right hscale (norm_nonneg _)).trans ?_
  rw [mul_assoc, cost, mul_assoc (1 + _)]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

private lemma term_bound (hξ : 0 < ξ) (hK : 1 ≤ K) (ht : 1 ≤ t)
    (htU : t ^ 22 = (U : ℝ)) (hM0 : 0 < M) (hM : M ≤ K * t ^ 10)
    (hB : 0 < B) (hz : CoeffBound U M B z) (hp : p ∈ tuples M) :
    ‖∑ n ∈ wideBand U, coeff z p n * exponential (phase (lead ξ p) (correction ξ p) n)‖ ≤
      5 * cost ξ K * t ^ 22 * B ^ 4 * decay t p := by
  have ht' := zero_lt_one.trans_le ht
  have hc := cost_pos hξ hK
  have hab : ⌈(U : ℝ) / 2⌉₊ ≤ 3 * U := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) U]
  have hpref (n : ℕ) (hn : n ∈ wideBand U) :
      ‖∑ i ∈ Icc ⌈(U : ℝ) / 2⌉₊ n, exponential (phase (lead ξ p) (correction ξ p) i)‖ ≤
        cost ξ K * t ^ 22 * decay t p := by
    apply prefix_bound hξ hK ht hM0 hM hp
    · rw [htU]
      exact Nat.le_ceil _
    · rw [htU]
      exact_mod_cast (mem_Icc.mp hn).2
  refine ((coeff_bound hB hz hp).abel hab (by unfold decay; positivity) hpref).trans_eq ?_
  ring

/-- The unnormalized fourth moment at U = t²². -/
theorem fourth_raw (hξ : 0 < ξ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : ℕ) (t M B : ℝ) (z : ℕ → ℕ → ℂ),
      1 ≤ t → t ^ 22 = (U : ℝ) → 1 ≤ M → M ≤ K * t ^ 10 → 0 < B → CoeffBound U M B z →
      (∑ n ∈ wideBand U, ‖radicalWave ξ M z n‖ ^ 4) ≤
        C * t ^ 22 * B ^ 4 * (1 + Real.log M) ^ 2 *
          (M ^ ((5 : ℝ) / 2) + M ^ ((7 : ℝ) / 2) / t ^ 9) := by
  obtain ⟨H, hH, hh⟩ := sum_decay
  have hc := cost_pos hξ hK
  refine ⟨5 * cost ξ K * H, by positivity, ?_⟩
  intro U t M B z ht htU hM hMt hB hz
  have ht' := zero_lt_one.trans_le ht
  refine (reduce ξ M z U).trans ?_
  refine (sum_le_sum (s := tuples M) fun p hp =>
    term_bound hξ hK ht htU (zero_lt_one.trans_le hM) hMt hB hz hp).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hh M t hM ht') (by positivity)).trans_eq (by ring)

end Chan.Cubic.Radical
