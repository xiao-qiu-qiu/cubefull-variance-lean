import CubicSample
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Summing the losses at the two endpoints -/

noncomputable section
namespace Chan.Cubic.Osc

def loss (x : ℝ) (k : ℤ) : ℝ := (1 + |x - k|)⁻¹

lemma loss_pos (x : ℝ) (k : ℤ) : 0 < loss x k := by unfold loss; positivity

private def index (m k : ℤ) :=
  if k ≤ m then (2 * (m-k) + 1).toNat else (2 * (k-m)).toNat

private lemma index_inj (m : ℤ) : Function.Injective (index m) := by
  intro i j h
  unfold index at h
  split_ifs at h <;> omega

lemma loss_sum {R x : ℝ} (hR : 2 ≤ R) (hx : |x| ≤ R) :
    ∑ k ∈ freq (cut R), loss x k ≤ 24 * (1 + Real.log R) := by
  let N := cut R
  let M := 4*N+1
  let J := index ⌊x⌋
  have hb : |x| ≤ (N:ℝ) := hx.trans (cut_ge hR)
  obtain ⟨hl,hr⟩ := abs_le.mp hb
  have h1 : -(N:ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; exact hl)
  have h2 : ⌊x⌋ ≤ (N:ℤ) := by exact_mod_cast (Int.floor_le x).trans hr
  have hj (k : ℤ) (hk : k ∈ freq N) : J k ∈ Finset.Icc 1 M := by
    rw [freq, Finset.mem_Icc] at hk
    rw [Finset.mem_Icc]
    unfold J index M
    split <;> omega
  have hp (k : ℤ) (hk : k ∈ freq N) : loss x k ≤ 2 * (J k : ℝ)⁻¹ := by
    have hi : 0 < (J k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp (hj k hk)).1
    rw [loss, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hi]
    unfold J index
    split
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      linarith [Int.floor_le x, le_abs_self (x-k)]
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      linarith [Int.lt_floor_add_one x, neg_le_abs (x-k)]
  have hh := harmonic_le_one_add_log M
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  have hm : (M:ℝ) ≤ 9 * R^4 := by
    have h : (N:ℝ) < R^4 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h4 := pow_le_pow_left₀ (by norm_num) hR 4
    unfold M
    push_cast
    linarith
  have hlog := Real.log_le_log (show 0 < (M:ℝ) by unfold M; positivity) hm
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  norm_num at hlog
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 M, 2*(m:ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_injOn J (index_inj _).injOn _ hp (by intros; positivity)
      intro j hj'
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj'
      exact hj k hk
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [hh, hlog, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9),
        Real.log_nonneg (by linarith : 1 ≤ R)]

end Chan.Cubic.Osc
