import CubicBand
import CubicLogIntegral
import CubicRecover
import CubicSpectral

/-! Fourier coefficients of the actual three-axis profile. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic
open Block

def aLevel (A : ℝ) := levelD (1/256) A (A/16) (16*A)
def bLevel (L : ℝ) := levelD ((4/3)/256) L L (2*L)
def cLevel (Q : ℝ) := levelD ((5/3)/256) Q Q (2*Q)

def fullCost (T H B D h k : ℝ) : ℕ → ℝ :=
  cost (fourAxis B h) (countAxis (T/period B D)) (fiveAxis D k) (T/H)

def weight (T B D h k : ℝ) : ℝ :=
  T/period B D * mass (B/h)^2 * mass (D/k)^2

lemma norm_symb (a b j c r : ℝ) :
    ‖symb (logAxis a b j c) (r/256)‖ = ‖remSum (j/256) r a b‖ := by
  rw [symb_log,norm_mul,exp_norm,mul_one]

lemma norm_atoms (a b j c r : ℝ) :
    ‖atoms (logAxis a b j c) (r/256)‖ = ‖dir (j/256) r a b‖ := by
  rw [atoms_log,norm_mul,exp_norm,mul_one]

lemma full_cost_eq (T H B D h k : ℝ) (n : ℕ) :
    fullCost T H B D h k n =
      let A := T/period B D
      let L := B/h
      let Q := D/k
      (‖remSum (1/256) n (A/16) (16*A)‖^2 *
        ‖remSum ((4/3)/256) n L (2*L)‖^2 *
        ‖dir ((5/3)/256) n Q (2*Q)‖^2) / (max (T/H) n)^2 := by
  simp only [fullCost,cost,countAxis,fourAxis,fiveAxis,norm_symb,norm_atoms]

lemma mass_ratio {Q D : ℝ} (hd : 1/2 ≤ D) (hq : 0 < Q) (hu : Q ≤ D) :
    Q^2 ≤ 2 * D * mass Q ^ 2 := by
  unfold mass
  rw [min_def]
  split
  · nlinarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg Q)]
  · rw [Real.sq_sqrt hq.le]
    nlinarith only [mul_le_mul_of_nonneg_right hu hq.le,sq_nonneg Q]

theorem third_coord {Q D : ℝ} {U n : ℕ} (hd : 1/2 ≤ D) (hq : 0 < Q) (hu : Q ≤ D)
    (hU : 1 ≤ U) (hn : n ∈ band U) :
    ‖dir ((5/3)/256) n Q (2*Q)‖^2 ≤
      1048576 * mass Q ^ 2 * (cLevel Q n + D/(U:ℝ)^2) := by
  have hn' := (band_mem.mp hn).1
  have hp : (0:ℝ) < U := by exact_mod_cast hU
  have hp' := hp.trans_le (Nat.cast_le.mpr hn')
  have h : (Q+2*Q)/(5/3/256*(n:ℝ)) ≤ 512*Q/U := by
    rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn' : (U:ℝ) ≤ n) hq.le,
      mul_pos hq hp]
  have h1 := (dir_le_rem hq (by linarith : Q ≤ 2*Q)
    (by norm_num : (0:ℝ) < 5/3/256) hp').trans (add_le_add le_rfl h)
  have hs : (512*Q/U)^2 ≤ 524288 * mass Q^2 * (D/(U:ℝ)^2) := by
    rw [div_pow,mul_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [mass_ratio hd hq hu]) (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  unfold cLevel
  have he := raw_level hq ((5/3)/256) Q (2*Q) n
  linarith only [hs,he,sq_nonneg (‖remSum ((5/3)/256) n Q (2*Q)‖-512*Q/U),
    sq_nonneg ‖remSum ((5/3)/256) n Q (2*Q)‖]

theorem full_cost_le {T H B D h k : ℝ} {U n : ℕ} (ht : Large T H B D) (hh : 1 ≤ h)
    (hk : 1 ≤ k) (hu : 1 ≤ U) (hn : n ∈ band U) :
    let A := T/period B D
    let L := B/h
    let Q := D/k
    let R := max (T/H) (U:ℝ)
    fullCost T H B D h k n ≤ (1048576 * weight T B D h k / R^2) *
      (bLevel L n * cLevel Q n * aLevel A n + D/(U:ℝ)^2 * (bLevel L n * aLevel A n)) := by
  intro A L Q R
  have hl : 0 < L := div_pos ht.bpos (zero_lt_one.trans_le hh)
  have hq : 0 < Q := div_pos ht.dpos (zero_lt_one.trans_le hk)
  have ha : 0 < A := ht.apos
  have hr : 0 < R := ht.rpos (le_max_left _ _)
  have hd : R ≤ max (T/H) n :=
    max_le_max le_rfl (Nat.cast_le.mpr (band_mem.mp hn).1)
  rw [full_cost_eq]
  dsimp only
  refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hr 2)
    (pow_le_pow_left₀ hr.le hd 2)).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right
      ((raw_level ha (1/256) (A/16) (16*A) n).le.trans
        (mul_le_mul_of_nonneg_right (mass_sq ha) (levelD_nonneg ..))) (sq_nonneg _))
    (third_coord ht.hd hq (div_le_self ht.dpos.le hk) hu hn) (sq_nonneg _)
    (mul_nonneg (mul_nonneg ha.le (levelD_nonneg ..)) (sq_nonneg _))) (sq_nonneg R)).trans_eq ?_
  rw [raw_level hl]
  unfold weight aLevel bLevel cLevel
  dsimp [A,L,Q]
  ring

end Chan.Cubic
