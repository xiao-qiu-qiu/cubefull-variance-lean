import CubicSmallDefs
import CubicCount
import CubicRatios

/-!
# Size bounds for the small bases

Write T/H = r^16. Both allowed collections have at most 4 r^14 bases,
while every period is at most 8 T / r^15. In particular a whole extra
period is harmless even at the shortest allowed scale r = 1.
-/

noncomputable section
open Finset

namespace Chan.Cubic.SmallWindow

structure Scale (T H : ℝ) (S : Finset Base) (r : ℝ) : Prop where
  hT : 0 < T
  hH : 1 ≤ H
  hr : 1 ≤ r
  time : T/H = r^16
  support : ∀ i ∈ S, good i.1 i.2 ∧ base i ≤ maxBase T H
  size : (S.card : ℝ) ≤ 4 * r^14
  width : maxBase T H / T ≤ 8 / r^15
  modes : 1 ≤ harmonics T H
  cutoff : r^128 ≤ 2 * (harmonics T H : ℝ)

variable {T H r : ℝ} {S : Finset Base}

private lemma rect_bound {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ i ∈ S, good i.1 i.2 ∧ base i ≤ maxBase T H ∧ (i.1 : ℝ) ≤ X ∧ (i.2 : ℝ) ≤ Y) :
    (S.card : ℝ) ≤ X * Y := by
  have sub : S ⊆ ratios X Y := by
    intro i hi
    obtain ⟨hg, _, hb, hc⟩ := h i hi
    exact mem_ratios.mpr ⟨Nat.pos_of_ne_zero hg.1.ne_zero, hb,
      Nat.pos_of_ne_zero hg.2.1.ne_zero, hc⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (card_ratios_le hX hY)

lemma scale (hs : Short T H) (hS : Dominant T H S ∨ Minor T H S) :
    ∃ r : ℝ, Scale T H S r := by
  have hH := zero_lt_one.trans_le hs.hh
  have hT := hH.trans_le hs.ht
  have hJ := (one_le_div hH).mpr hs.ht
  have hJ0 := zero_lt_one.trans_le hJ
  let r := (T/H) ^ ((1 : ℝ)/16)
  have hr : 1 ≤ r := Real.one_le_rpow hJ (by norm_num)
  have hr0 := zero_lt_one.trans_le hr
  have he : T/H = r^16 := by
    unfold r
    rw [← Real.rpow_mul_natCast hJ0.le]
    norm_num
  have hsmall {e : ℝ} (h : e ≤ 1/16) : (T/H)^e ≤ r :=
    Real.rpow_le_rpow_of_exponent_le hJ h
  have hpow : H ^ ((3 : ℝ)/4) ≤ r^12 := by
    have hh : H ≤ T/H :=
      (pow_le_pow_iff_left₀ hH.le hJ0.le (by decide : (9 : ℕ) ≠ 0)).mp
        (hs.range.trans (pow_le_pow_right₀ hJ (by decide)))
    refine (Real.rpow_le_rpow hH.le hh (by norm_num : (0 : ℝ) ≤ 3/4)).trans_eq ?_
    rw [he, ← Real.rpow_natCast_mul hr0.le]
    norm_num
  have hm : 1 ≤ harmonics T H := Nat.floor_pos.mpr (one_le_pow₀ hJ)
  refine ⟨r, hT, hs.hh, hr, he, ?_, ?_, ?_, hm, ?_⟩
  · rcases hS with h | ⟨_, _, _, _, _, h⟩ <;>
      exact fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩
  · rcases hS with h | ⟨X, Y, hX, hY, hxy, h⟩
    · refine (rect_bound (by positivity) (by positivity) h).trans ?_
      calc
        _ ≤ 2 * r^12 * r * (2 * r) := by
          gcongr
          · exact hsmall (by norm_num)
          · exact hsmall (by norm_num)
        _ = 4 * r^14 := by ring
    · refine (rect_bound (zero_le_one.trans hX) (zero_le_one.trans hY) h).trans
        (hxy.trans ?_)
      have hu : 1 ≤ (T/H)^((1 : ℝ)/100) := Real.one_le_rpow hJ (by norm_num)
      exact (div_le_self (by positivity) hu).trans (mul_le_mul_of_nonneg_left
        (hpow.trans (pow_le_pow_right₀ hr (by decide))) (by norm_num))
  · unfold maxBase
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hsmall (by norm_num : (1 : ℝ)/75 ≤ 1/16)) (by positivity : 0 ≤ 8*H)) hT.le).trans_eq ?_
    have htime : T = H * r^16 := by rw [← he, mul_div_cancel₀ _ hH.ne']
    rw [htime]
    field_simp
  · have h1 : (1 : ℝ) ≤ harmonics T H := Nat.one_le_cast.mpr hm
    have hh : (T/H)^8 < (harmonics T H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hh' : (T/H)^8 = r^128 := by rw [he, ← pow_mul]
    linarith only [h1, hh, hh']

lemma Scale.period_bound (s : Scale T H S r) {i : Base} (hi : i ∈ S) :
    base i ≤ 8*T := by
  have h : maxBase T H / T ≤ 8 :=
    s.width.trans (div_le_self (by norm_num) (one_le_pow₀ s.hr))
  exact (s.support i hi).2.trans ((div_le_iff₀ s.hT).mp h)

lemma Scale.loss (s : Scale T H S r) {p : ℝ} (hp : 0 ≤ p) :
    1/r ≤ H ^ p / (T/H) ^ ((1 : ℝ)/800) := by
  have hr := zero_lt_one.trans_le s.hr
  have h : (T/H) ^ ((1 : ℝ)/800) ≤ r := by
    rw [s.time, ← Real.rpow_natCast_mul hr.le]
    exact Real.rpow_le_self_of_one_le s.hr (by norm_num)
  rw [div_le_div_iff₀ hr (by rw [s.time]; positivity), one_mul]
  exact h.trans (le_mul_of_one_le_left hr.le (Real.one_le_rpow s.hH hp))

end Chan.Cubic.SmallWindow
