import CubicCost

/-! The zero-frequency contribution of a finite rectangle. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic
open Transition

private lemma dir_zero {a b : ℝ} (hab : a ≤ b) (ξ : ℝ) :
    dir ξ 0 a b = (↑((⌊b⌋₊:ℝ) - (⌊a⌋₊:ℝ)) : ℂ) := by
  simp [dir,lattice,exponential,Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono hab)]

lemma dir_zero_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ξ : ℝ) :
    ‖dir ξ 0 a b‖ ≤ b := by
  rw [dir_zero hab,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.floor_mono hab)))]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.floor_le (ha.trans hab))

private lemma rem_zero {a b : ℝ} (hab : a ≤ b) (ξ : ℝ) :
    remSum ξ 0 a b = (↑(((⌊b⌋₊:ℝ)-(⌊a⌋₊:ℝ)) - (b-a)) : ℂ) := by
  rw [remSum,dir_zero hab]
  simp [exponential,Real.volume_real_Ioc_of_le hab]

lemma rem_zero_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ξ : ℝ) :
    ‖remSum ξ 0 a b‖ ≤ 1 := by
  rw [rem_zero hab,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one b,Nat.floor_le ha],
    by linarith [Nat.lt_floor_add_one a,Nat.floor_le (ha.trans hab)]⟩

lemma zero_four {L : ℝ} (hl : 0 < L) (ξ : ℝ) :
    ‖remSum ξ 0 L (2*L)‖^2 ≤ 4 * mass L^2 := by
  have he : L ≤ 2*L := by linarith
  have h1 := rem_zero_le hl.le he ξ
  rw [mass,min_def]
  split
  · have hd : ‖remSum ξ 0 L (2*L)‖ ≤ 2*L := by
      rw [rem_zero he,Complex.norm_real,Real.norm_eq_abs]
      have hlo : (⌊L⌋₊:ℝ) ≤ ⌊2*L⌋₊ := Nat.cast_le.mpr (Nat.floor_mono he)
      have h0 : (0:ℝ) ≤ ⌊L⌋₊ := Nat.cast_nonneg _
      have h2 := Nat.floor_le (hl.le.trans he)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact (pow_le_pow_left₀ (_root_.norm_nonneg _) hd 2).trans_eq (by ring)
  · rename_i hL
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (not_le.mp hL).le 2
    rw [Real.sq_sqrt hl.le] at h2 ⊢
    have hh : 1 ≤ L := by nlinarith
    nlinarith [_root_.norm_nonneg (remSum ξ 0 L (2*L))]

theorem Large.zero_cost {T H B D h k : ℝ} (q : Large T H B D) (hh : 1 ≤ h) (hk : 1 ≤ k) :
    fullCost T H B D h k 0 ≤ 8192 *
      (normalizer H B D h k / (T/H)^((1:ℝ)/30000)) := by
  let J := T/H
  let A := T/period B D
  let L := B/h
  let Q := D/k
  have hJ : 0 < J := q.rpos le_rfl
  have hA : 0 < A := q.apos
  have hL : 0 < L := div_pos q.bpos (zero_lt_one.trans_le hh)
  have hQ : 0 < Q := div_pos q.dpos (zero_lt_one.trans_le hk)
  have h1 : ‖remSum (1/256) 0 (A/16) (16*A)‖^2 ≤ 16*A := by
    have ht := (pow_le_pow_left₀ (_root_.norm_nonneg _)
      (rem_zero_le (by positivity : 0 ≤ A/16) (by linarith : A/16 ≤ 16*A) (1/256)) 2)
    have ha : 1/16 ≤ A := q.amin
    linarith
  have h2 := zero_four hL ((4/3)/256)
  have h3 : ‖dir ((5/3)/256) 0 Q (2*Q)‖^2 ≤ 8*D * mass Q^2 := by
    refine (pow_le_pow_left₀ (_root_.norm_nonneg _) (dir_zero_le hQ.le (by linarith : Q ≤ 2*Q)
      ((5/3)/256)) 2).trans ?_
    linarith only [mass_ratio q.hd hQ (div_le_self q.dpos.le hk)]
  have h4 := mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) h3
    (sq_nonneg _) (by positivity)
  rw [full_cost_eq]
  simp only [Nat.cast_zero,max_eq_left (show 0 ≤ T/H from hJ.le)]
  refine (div_le_div_of_nonneg_right h4 (sq_nonneg J)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.shorten le_rfl h k) (by norm_num : (0:ℝ) ≤ 8192))
  have hw : 0 ≤ weight T B D h k / J := div_nonneg (q.wt_nonneg h k) hJ.le
  have hm := q.last_size le_rfl
  have hg := q.allow_pos le_rfl
  calc
    _ = (512 * weight T B D h k / J) * (D / J) := by
      unfold weight
      unfold A L Q
      ring
    _ ≤ (512 * weight T B D h k / J) * (16 * allowance T H B D J ^ ((71:ℝ)/72)) := by
      have hw' := q.wt_nonneg h k
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ hJ]
      exact hm.trans_eq (by unfold J; ring)
    _ = 8192 * ((weight T B D h k / J) * 1 * allowance T H B D J ^ ((71:ℝ)/72)) := by ring
    _ ≤ _ := by
      have hx : 1 ≤ (J^((1:ℝ)/200000))^2 :=
        one_le_pow₀ (Real.one_le_rpow q.joint (by norm_num))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx hw) (by positivity)) (by norm_num)

end Chan.Cubic
