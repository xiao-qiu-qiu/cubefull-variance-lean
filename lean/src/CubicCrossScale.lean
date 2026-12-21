import CubicNear
import CubicSmallDefs

/-!
# Scales for the small-base frequency count

Put r = (T / H)^(1/1200) and w = H^(3/4) / r^12. All subsequent comparisons
use integer powers. The final target is w r^6, leaving room for the logarithms
from ratio counting, the reciprocal kernel and the harmonic weights.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
open Finset
namespace Chan.Cubic.Cross

structure Scale (T H r w : ℝ) : Prop where
  h_one : 1 ≤ H
  r_one : 1 ≤ r
  w_pos : 0 < w
  h_max : H ≤ r^1200
  w_max : w ≤ r^900
  time : T = H * r^1200
  period_max : maxBase T H = 8 * H * r^16
  cube : H^3 = w^4 * r^48

def Covered (P r w : ℝ) (S : Finset Base) : Prop :=
  Frame P (2 * w * r^24) (2 * r^24) S ∨
    ∃ B D : ℝ, Frame P B D S ∧ B * D ≤ 4 * w

variable {T H r w X Y u : ℝ} {S : Finset Base}

theorem normalize (hs : Short T H) (hS : Dominant T H S ∨ Minor T H S) :
    ∃ r w : ℝ, Scale T H r w ∧ Covered (maxBase T H) r w S ∧
      harmonics T H = ⌊r^9600⌋₊ ∧ w * r^6 = H^((3 : ℝ)/4) / (T/H)^((1 : ℝ)/200) := by
  have hH := hs.hh
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hJ := (one_le_div hH₀).mpr hs.ht
  have hJ₀ := zero_lt_one.trans_le hJ
  let r := (T/H)^((1 : ℝ)/1200)
  let w := H^((3 : ℝ)/4) / r^12
  have hr : 1 ≤ r := Real.one_le_rpow hJ (by norm_num)
  have hw : 0 < w := by unfold w; positivity
  have hrpow (n : ℕ) : r^n = (T/H)^((1 : ℝ)/1200 * n) :=
    (Real.rpow_mul_natCast hJ₀.le _ n).symm
  have hrt : T/H = r^1200 := by rw [hrpow]; norm_num
  have hp : (T/H)^((1 : ℝ)/75) = r^16 := by rw [hrpow]; norm_num
  have hb : (T/H)^((1 : ℝ)/100) = r^12 := by rw [hrpow]; norm_num
  have hd : (T/H)^((1 : ℝ)/50) = r^24 := by rw [hrpow]; norm_num
  have hwA : w * r^12 = H^((3 : ℝ)/4) := div_mul_cancel₀ _ (by positivity)
  have hHmax : H ≤ r^1200 := by
    rw [← hrt]
    exact (pow_le_pow_iff_left₀ hH₀.le hJ₀.le (by decide : (9 : ℕ) ≠ 0)).mp
      (hs.range.trans (pow_le_pow_right₀ hJ (by decide)))
  have hA : H^((3 : ℝ)/4) ≤ r^900 := by
    refine (Real.rpow_le_rpow hH₀.le hHmax (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hwmax := (le_mul_of_one_le_right hw.le (one_le_pow₀ hr (n := 12))).trans
    (hwA.le.trans hA)
  have hP : 0 < maxBase T H := by rw [maxBase, hp]; positivity
  refine ⟨r, w, ⟨hH, hr, hw, hHmax, hwmax, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← hrt, mul_div_cancel₀ _ hH₀.ne']
  · rw [maxBase, hp]
  · calc
      H^3 = (H^((3 : ℝ)/4))^4 := by rw [← Real.rpow_mul_natCast hH₀.le]; norm_num
      _ = _ := by rw [← hwA]; ring
  · rcases hS with h | ⟨B, D, hB, hD, hBD, hm⟩
    · left
      have he : 2 * H^((3 : ℝ)/4) * (T/H)^((1 : ℝ)/100) = 2 * w * r^24 := by
        rw [← hwA, hb]
        ring
      refine ⟨hP, ?_, ?_, ?_⟩
      · rw [← he]
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow hH (by norm_num)))
          (Real.one_le_rpow hJ (by norm_num))
      · exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hr)
      · intro i hi
        rw [← he, ← hd]
        exact h i hi
    · right
      refine ⟨B, D, ⟨hP, hB, hD, hm⟩, hBD.trans_eq ?_⟩
      rw [hb, mul_div_assoc]
  · rw [harmonics, hrpow]
    norm_num
  · have he : (T/H)^((1 : ℝ)/200) = r^6 := by rw [hrpow]; norm_num
    rw [he, eq_div_iff (by positivity), ← hwA]
    ring

lemma Scale.time_pos (s : Scale T H r w) : 0 < T := by
  have := s.h_one
  have := s.r_one
  rw [s.time]
  positivity

lemma Scale.time_le (s : Scale T H r w) : T ≤ r^2400 := by
  rw [s.time]
  exact (mul_le_mul_of_nonneg_right s.h_max (by positivity : 0 ≤ r^1200)).trans_eq (by ring)

lemma log_width {x : ℝ} (hr : 1 ≤ r) (hx : 1 ≤ x) (hu : x ≤ 4 * r^9600) :
    Real.log x ≤ 10000 * r := by
  have h := Real.log_le_log (zero_lt_one.trans_le hx) hu
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  norm_num at h
  linarith only [h, hr, Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hr),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private lemma volume (s : Scale T H r w) (hu : 1 ≤ u) {B D : ℝ}
    (hBD : 0 ≤ B * D) (hsize : B * D ≤ 4 * w * r^48) :
    u / T * maxBase T H * (B * D)^2 ≤ 128 * u * w := by
  have hr := s.r_one
  have hw := s.w_pos
  have hh := s.h_one
  have hwr := s.w_max.trans (pow_le_pow_right₀ hr (by decide : 900 ≤ 1088))
  rw [s.period_max, s.time, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ u * (8 * H * r^16) * (4 * w * r^48)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBD hsize _) (by positivity)
    _ = 128 * u * w * H * r^112 * w := by ring
    _ ≤ 128 * u * w * H * r^112 * r^1088 := mul_le_mul_of_nonneg_left hwr (by positivity)
    _ = _ := by ring

private lemma low_det (s : Scale T H r w) (hu : 1 ≤ u) :
    3 * (u / T) * (maxBase T H)^4 * (r^300)^2 ≤ (16 * u * w / r^48)^4 := by
  have hr := s.r_one
  have hw := s.w_pos
  have hh := s.h_one
  rw [s.period_max, s.time, ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 12288 * u * H * H^3 * r^856 := by ring
    _ = 12288 * u * H * w^4 * r^904 := by rw [s.cube]; ring
    _ ≤ 65536 * u^4 * H * w^4 * r^1200 := by
      have hu4 : u ≤ u^4 := by simpa using pow_le_pow_right₀ hu (by decide : 1 ≤ 4)
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hu4 (by positivity)
          (by norm_num)) (by positivity)) (by positivity))
        (pow_le_pow_right₀ hr (by decide)) (by positivity) (by positivity)
    _ = _ := by ring

private lemma log_pair (s : Scale T H r w) {B D : ℝ} (hB : 1 ≤ B) (hD : 1 ≤ D)
    (hBmax : B ≤ 4 * w * r^48) (hDmax : D ≤ 4 * r^9600) :
    2 + Real.log B + Real.log D ≤ 30000 * r := by
  have hr := s.r_one
  have h : B ≤ 4 * r^9600 := by
    calc
      _ ≤ 4 * r^900 * r^48 := hBmax.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left s.w_max (by norm_num)) (by positivity))
      _ = 4 * r^948 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (by norm_num)
  linarith only [hr, log_width hr hB h, log_width hr hD hDmax]

private lemma minor_cost (s : Scale T H r w) {B D : ℝ} (h : Frame (maxBase T H) B D S)
    (hBD : B * D ≤ 4 * w) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hu : 1 ≤ u) :
    ((near S X Y (u/T)).card : ℝ) ≤ X * Y * (240000 * w * r + 1536 * u * w) := by
  have hb := h.b_one
  have hd := h.d_one
  have hr := s.r_one
  have hw := s.w_pos
  have ht := s.time_pos
  have hs := hBD.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr (n := 48)))
  have hdb : D ≤ 4 * r^9600 := by
    have hdw := (le_mul_of_one_le_left (by positivity) hb).trans hBD
    exact hdw.trans (mul_le_mul_of_nonneg_left
      (s.w_max.trans (pow_le_pow_right₀ hr (by decide))) (by norm_num))
  have hl := log_pair s hb hd ((le_mul_of_one_le_right (by positivity) hd).trans hs) hdb
  have hv := volume s hu (by positivity) hs
  have hl₁ := Real.log_nonneg hb
  have hl₂ := Real.log_nonneg hd
  have hmain := mul_le_mul hBD hl (by positivity) (by positivity)
  refine (minor_count h hX hY (div_nonneg (zero_le_one.trans hu) ht.le)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hmain, hv, mul_nonneg hw.le (zero_le_one.trans hr)]

private lemma dominant_cost (s : Scale T H r w)
    (h : Frame (maxBase T H) (2 * w * r^24) (2 * r^24) S)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hXm : X ≤ r^9600) (hu : 1 ≤ u) :
    ((near S X Y (u/T)).card : ℝ) ≤ X * Y * (240000 * w * r + 1536 * u * w) := by
  let B := 2 * w * r^24
  let D := 2 * r^24
  change Frame (maxBase T H) B D S at h
  have hb := h.b_one
  have hd := h.d_one
  have hr := s.r_one
  have hw := s.w_pos
  have hδ := div_nonneg (zero_le_one.trans hu) s.time_pos.le
  have hs : B * D = 4 * w * r^48 := by unfold B D; ring
  have hv := volume s hu (by positivity) hs.le
  rcases le_total (X * Y) (r^300) with hm | hm
  · have hxm := (le_mul_of_one_le_right (by positivity) hY).trans hm
    have hym := (le_mul_of_one_le_left (by positivity) hX).trans hm
    refine (low_count h hX hY hδ hxm hym (by positivity) (low_det s hu)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : D^2 * (16 * u * w / r^48) = 64 * u * w := by
      unfold D
      rw [← mul_div_assoc, div_eq_iff (by positivity)]
      ring
    linarith only [he, hv, show 0 ≤ u * w by positivity, show 0 ≤ w * r by positivity]
  · have hl := log_pair s hb hX ((le_mul_of_one_le_right (by positivity) hd).trans hs.le)
      (hXm.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
    have hroot : r^72 ≤ Real.sqrt (X * Y) := by
      apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
      rw [← pow_mul]
      exact (pow_le_pow_right₀ hr (by decide)).trans hm
    have hB : D^2 * B ≤ 8 * w * Real.sqrt (X * Y) := by
      rw [show D^2 * B = 8 * w * r^72 by unfold D B; ring]
      exact mul_le_mul_of_nonneg_left hroot (by positivity)
    have hsq := mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg (X * Y))
    rw [mul_assoc (8 * w), Real.mul_self_sqrt (by positivity)] at hsq
    have hl₁ := Real.log_nonneg hb
    have hl₂ := Real.log_nonneg hX
    have hmain := mul_le_mul hsq hl (by positivity) (by positivity)
    refine (high_count h hX hY hδ).trans ?_
    linarith only [hmain, mul_le_mul_of_nonneg_left hv (show 0 ≤ X * Y by positivity)]

/-- Uniform estimate for every rectangular harmonic prefix at distance u / T. -/
theorem near_bound (s : Scale T H r w) (hs : Covered (maxBase T H) r w S)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hXm : X ≤ r^9600) (hu : 1 ≤ u) :
    ((near S X Y (u/T)).card : ℝ) ≤ 300000 * w * r * (X * Y) * u := by
  have hc : ((near S X Y (u/T)).card : ℝ) ≤ X * Y * (240000 * w * r + 1536 * u * w) := by
    rcases hs with h | ⟨_, _, h, hsize⟩
    · exact dominant_cost s h hX hY hXm hu
    · exact minor_cost s h hsize hX hY hu
  have hr := s.r_one
  have hw := s.w_pos
  refine hc.trans ?_
  calc
    _ ≤ X * Y * (300000 * w * r * u) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h₁ := le_mul_of_one_le_right (show 0 ≤ w * r by positivity) hu
      have h₂ := le_mul_of_one_le_right (show 0 ≤ u * w by positivity) hr
      linarith only [h₁, h₂, show 0 ≤ w * r * u by positivity]
    _ = _ := by ring

end Chan.Cubic.Cross
