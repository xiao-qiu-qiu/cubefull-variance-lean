import CubicDefs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp

/-!
# Packing logarithms of positive integer ratios

The determinant of two distinct slopes is divisible by the product of
their gcds. This gives disjoint integer codes for the slopes in an interval,
with consecutive codes along each slope. For two rectangles we count each
pair in a direction determined by the gcds divided by the square roots
of the respective areas.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
open Finset
namespace Chan.Cubic

def ratios (X Y : ℝ) : Finset Base :=
  Icc 1 ⌊X⌋₊ ×ˢ Icc 1 ⌊Y⌋₊

def lr (i : Base) : ℝ := Real.log i.1 - Real.log i.2

lemma mem_ratios {i : Base} {X Y : ℝ} :
    i ∈ ratios X Y ↔ 1 ≤ i.1 ∧ (i.1 : ℝ) ≤ X ∧ 1 ≤ i.2 ∧ (i.2 : ℝ) ≤ Y := by
  rw [ratios, mem_product, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨⟨ha, hx⟩, hb, hy⟩
    exact ⟨ha, (Nat.le_floor_iff' (Nat.ne_of_gt ha)).mp hx,
      hb, (Nat.le_floor_iff' (Nat.ne_of_gt hb)).mp hy⟩
  · rintro ⟨ha, hx, hb, hy⟩
    exact ⟨⟨ha, Nat.le_floor hx⟩, hb, Nat.le_floor hy⟩

lemma card_ratios_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ((ratios X Y).card : ℝ) ≤ X * Y := by
  rw [ratios, card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.add_sub_cancel, Nat.cast_mul]
  exact mul_le_mul (Nat.floor_le hX) (Nat.floor_le hY) (Nat.cast_nonneg _) hX

private lemma log_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b - a ≤ b * (Real.log b - Real.log a) := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hb.le
  rw [mul_sub b (a / b) 1, mul_div_cancel₀ _ hb.ne', mul_one] at hh
  linarith only [hh]

private lemma lr_sub {X Y : ℝ} {i l : Base} (hi : i ∈ ratios X Y) (hl : l ∈ ratios X Y) :
    lr i - lr l =
      Real.log ((i.1 : ℝ) * l.2) - Real.log ((l.1 : ℝ) * i.2) := by
  obtain ⟨hi₁, _, hi₂, _⟩ := mem_ratios.mp hi
  obtain ⟨hl₁, _, hl₂, _⟩ := mem_ratios.mp hl
  rw [lr, lr, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring

/-- With both gcds equal to g this gives separation by g² / (X Y). -/
theorem lr_gap {X Y : ℝ} {i l : Base} (hi : i ∈ ratios X Y) (hl : l ∈ ratios X Y)
    (hlt : lr i < lr l) :
    (i.1.gcd i.2 : ℝ) * (l.1.gcd l.2 : ℝ) ≤ X * Y * (lr l - lr i) := by
  obtain ⟨hi₁, _, hi₂, hiY⟩ := mem_ratios.mp hi
  obtain ⟨hl₁, hlX, hl₂, _⟩ := mem_ratios.mp hl
  have hreal : (i.1 : ℝ) * l.2 < (l.1 : ℝ) * i.2 := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), ← sub_pos, ← lr_sub hl hi]
    exact sub_pos.mpr hlt
  have hnat : i.1 * l.2 < l.1 * i.2 := by exact_mod_cast hreal
  have ha : i.1.gcd i.2 * l.1.gcd l.2 ∣ i.1 * l.2 :=
    mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hb : i.1.gcd i.2 * l.1.gcd l.2 ∣ l.1 * i.2 := by
    rw [mul_comm l.1 i.2]
    exact mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hdet := Nat.le_of_dvd (Nat.sub_pos_of_lt hnat) (Nat.dvd_sub hb ha)
  calc
    _ ≤ (l.1 : ℝ) * i.2 - (i.1 : ℝ) * l.2 := by
      have hc := Nat.cast_le (α := ℝ) |>.mpr hdet
      rwa [Nat.cast_sub hnat.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hc
    _ ≤ (l.1 : ℝ) * i.2 * (lr l - lr i) := by
      rw [lr_sub hl hi]
      exact log_gap (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hlX hiY (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hlX))
      (sub_nonneg.mpr hlt.le)

private lemma eq_of_lr_gcd {X Y : ℝ} {i l : Base} (hi : i ∈ ratios X Y)
    (hl : l ∈ ratios X Y) (he : lr i = lr l) (hg : i.1.gcd i.2 = l.1.gcd l.2) :
    i = l := by
  obtain ⟨hi₁, _, hi₂, _⟩ := mem_ratios.mp hi
  obtain ⟨hl₁, _, hl₂, _⟩ := mem_ratios.mp hl
  have hlog := sub_eq_zero.mp ((lr_sub hi hl).symm.trans (sub_eq_zero.mpr he))
  have hcross : i.1 * l.2 = l.1 * i.2 := by
    exact_mod_cast Real.log_injOn_pos (show 0 < (i.1 : ℝ) * l.2 by positivity)
      (show 0 < (l.1 : ℝ) * i.2 by positivity) hlog
  have hprod : i.1 * l.1.gcd l.2 = l.1 * i.1.gcd i.2 := by
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, mul_comm i.1 l.1, hcross]
  rw [← hg] at hprod
  have hfirst := Nat.mul_right_cancel (Nat.gcd_pos_of_pos_left _ hi₁) hprod
  rw [← hfirst] at hcross
  exact Prod.ext hfirst (Nat.mul_left_cancel hi₁ hcross.symm)

private def packCode (L j a : ℝ) (i : Base) : ℕ :=
  ⌊L * (j * lr i - a)⌋₊ + i.1.gcd i.2

private lemma code_lt {X Y j a : ℝ} {i l : Base} (hi : i ∈ ratios X Y)
    (hl : l ∈ ratios X Y) (hXY : 0 ≤ X * Y) (hj : 1 ≤ j) (ha : a ≤ j * lr i)
    (hlt : lr i < lr l) : packCode (X * Y) j a i < packCode (X * Y) j a l := by
  have hg : 0 < l.1.gcd l.2 := Nat.gcd_pos_of_pos_left _ (mem_ratios.mp hl).1
  have hscaled : (i.1.gcd i.2 : ℝ) ≤ X * Y * (j * (lr l - lr i)) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hg)).trans
      ((lr_gap hi hl hlt).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (sub_nonneg.mpr hlt.le) hj) hXY))
  have hstep : X * Y * (j * lr i - a) + (i.1.gcd i.2 : ℝ) ≤ X * Y * (j * lr l - a) := by
    linarith only [hscaled]
  have hfloor := Nat.floor_mono hstep
  rw [Nat.floor_add_natCast (mul_nonneg hXY (sub_nonneg.mpr ha))] at hfloor
  exact lt_of_le_of_lt hfloor (Nat.lt_add_of_pos_right hg)

/-- The gcd cap is paid only once, including all repetitions of a slope. -/
theorem one_ratio_le {X Y j z δ G : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hj : 1 ≤ j)
    (hδ : 0 ≤ δ) (hG : 0 ≤ G) :
    (((ratios X Y).filter fun i => |j * lr i - z| ≤ δ ∧ (i.1.gcd i.2 : ℝ) ≤ G).card : ℝ) ≤
      G + 2 * δ * (X * Y) := by
  have hXY : 0 ≤ X * Y := by positivity
  let S := (ratios X Y).filter fun i => |j * lr i - z| ≤ δ ∧ (i.1.gcd i.2 : ℝ) ≤ G
  have hcard : S.card ≤ (Icc 1 ⌊G + 2 * δ * (X * Y)⌋₊).card := by
    apply card_le_card_of_injOn (packCode (X * Y) j (z - δ))
    · intro i hi
      obtain ⟨hm, hdist, hg⟩ := mem_filter.mp hi
      obtain ⟨hlo, hhi⟩ := abs_le.mp hdist
      refine mem_Icc.mpr ⟨(Nat.gcd_pos_of_pos_left _ (mem_ratios.mp hm).1).trans_le
        (Nat.le_add_left _ _), Nat.le_floor ?_⟩
      rw [packCode, Nat.cast_add]
      have hfloor := Nat.floor_le (mul_nonneg hXY
        (show 0 ≤ j * lr i - (z - δ) by linarith only [hlo]))
      have hu := mul_le_mul_of_nonneg_left
        (show j * lr i - (z - δ) ≤ 2 * δ by linarith only [hhi]) hXY
      linarith only [hfloor, hu, hg]
    · intro i hi l hl he
      obtain ⟨him, hdi, _⟩ := mem_filter.mp hi
      obtain ⟨hlm, hdl, _⟩ := mem_filter.mp hl
      rcases lt_trichotomy (lr i) (lr l) with h | h | h
      · have ha : z - δ ≤ j * lr i := by linarith only [(abs_le.mp hdi).1]
        exact ((code_lt him hlm hXY hj ha h).ne he).elim
      · apply eq_of_lr_gcd him hlm h
        simpa only [packCode, h, Nat.add_right_inj] using he
      · have ha : z - δ ≤ j * lr l := by linarith only [(abs_le.mp hdl).1]
        exact ((code_lt hlm him hXY hj ha h).ne he.symm).elim
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))

theorem one_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y j z δ G : ℝ, 1 ≤ X → 1 ≤ Y → 1 ≤ j → 0 ≤ δ → 0 ≤ G →
      (((ratios X Y).filter fun i =>
        |j * lr i - z| ≤ δ ∧ (i.1.gcd i.2 : ℝ) ≤ G).card : ℝ) ≤ C * (G + δ * (X * Y)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro X Y j z δ G hX hY hj hδ hG
  exact (one_ratio_le (z := z) hX hY hj hδ hG).trans (by linarith only [hG])

private lemma multiples_le {X : ℝ} {g : ℕ} (hX : 0 ≤ X) (hg : 0 < g) :
    (((Icc 1 ⌊X⌋₊).filter fun n => g ∣ n).card : ℝ) ≤ X / g := by
  have hI : Icc 1 ⌊X⌋₊ = Ioc 0 ⌊X⌋₊ := by
    ext n
    rw [mem_Icc, mem_Ioc]
    exact Iff.rfl
  rw [hI, Nat.Ioc_filter_dvd_card_eq_div, le_div_iff₀ (Nat.cast_pos.mpr hg)]
  apply le_trans _ (Nat.floor_le hX)
  exact_mod_cast Nat.div_mul_le_self ⌊X⌋₊ g

/-- Each exact gcd class lies in the product of the two sets of multiples. -/
theorem card_ratios_gcd_le {X Y : ℝ} {g : ℕ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hg : 0 < g) :
    (((ratios X Y).filter fun i => i.1.gcd i.2 = g).card : ℝ) ≤ X * Y / (g : ℝ)^2 := by
  have hs : ((ratios X Y).filter fun i => i.1.gcd i.2 = g) ⊆
      ((Icc 1 ⌊X⌋₊).filter fun n => g ∣ n) ×ˢ ((Icc 1 ⌊Y⌋₊).filter fun n => g ∣ n) := by
    intro i hi
    obtain ⟨hm, he⟩ := mem_filter.mp hi
    obtain ⟨hx, hy⟩ := mem_product.mp hm
    rw [← he]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hx, Nat.gcd_dvd_left _ _⟩,
      mem_filter.mpr ⟨hy, Nat.gcd_dvd_right _ _⟩⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product, Nat.cast_mul, sq, ← div_mul_div_comm]
  exact mul_le_mul (multiples_le hX hg) (multiples_le hY hg) (Nat.cast_nonneg _) (by positivity)

/-- Total gcd weight of a rectangle. Only the first coordinate enters the logarithm. -/
theorem ratio_gcd_mass {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    ∑ i ∈ ratios X Y, (i.1.gcd i.2 : ℝ) ≤ X * Y * (1 + Real.log X) := by
  have hmap (i : Base) (hi : i ∈ ratios X Y) : i.1.gcd i.2 ∈ Icc 1 ⌊X⌋₊ := by
    obtain ⟨ha, hx⟩ := mem_Icc.mp (mem_product.mp hi).1
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ ha,
      (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)).trans hx⟩
  rw [← sum_fiberwise_of_maps_to' hmap (fun g : ℕ => (g : ℝ))]
  calc
    _ ≤ ∑ g ∈ Icc 1 ⌊X⌋₊, X * Y * (g : ℝ)⁻¹ := by
      refine sum_le_sum fun g hg => ?_
      have hg₀ : 0 < g := (mem_Icc.mp hg).1
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right
        (card_ratios_gcd_le (zero_le_one.trans hX) (zero_le_one.trans hY) hg₀)
        (Nat.cast_nonneg g)).trans ?_
      exact le_of_eq (by field_simp)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_floor_le_one_add_log X hX

-- Count y in the row of x when gcd(y) / B ≤ gcd(x) / A.
private def charge (A B k z δ : ℝ) (x y : Base) : ℝ :=
  if |k * lr y - z| ≤ δ ∧ (y.1.gcd y.2 : ℝ) ≤ (x.1.gcd x.2 : ℝ) * B / A then 1 else 0

private lemma charge_sum {X Y U V A B k δ : ℝ}
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hA : 0 < A) (hB : 0 < B) (harea : A^2 = X * Y)
    (hk : 1 ≤ k) (hδ : 0 ≤ δ) (center : Base → ℝ) :
    ∑ x ∈ ratios X Y, ∑ y ∈ ratios U V, charge A B k (center x) δ x y ≤
      A * B * (1 + Real.log X) + 2 * δ * (X * Y) * (U * V) := by
  calc
    _ ≤ ∑ x ∈ ratios X Y, ((x.1.gcd x.2 : ℝ) * B / A + 2 * δ * (U * V)) := by
      refine sum_le_sum fun x _ => ?_
      unfold charge
      rw [sum_boole]
      exact one_ratio_le hU hV hk hδ (by positivity)
    _ = (∑ x ∈ ratios X Y, (x.1.gcd x.2 : ℝ)) * B / A +
        ((ratios X Y).card : ℝ) * (2 * δ * (U * V)) := by
      rw [sum_add_distrib, ← sum_div, ← sum_mul, sum_const, nsmul_eq_mul]
    _ ≤ X * Y * (1 + Real.log X) * B / A + X * Y * (2 * δ * (U * V)) :=
      add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ratio_gcd_mass hX hY) hB.le) hA.le)
        (mul_le_mul_of_nonneg_right (card_ratios_le (zero_le_one.trans hX)
          (zero_le_one.trans hY)) (by positivity))
    _ = _ := by
      rw [← harea]
      field_simp

private lemma charge_cover {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (j k z δ : ℝ) (x y : Base) :
    (if |j * lr x - k * lr y - z| ≤ δ then (1 : ℝ) else 0) ≤
      charge A B k (j * lr x - z) δ x y + charge B A j (k * lr y + z) δ y x := by
  unfold charge
  by_cases h : |j * lr x - k * lr y - z| ≤ δ
  · rw [ite_eq_left h]
    rcases le_total ((y.1.gcd y.2 : ℝ) * A) ((x.1.gcd x.2 : ℝ) * B) with hg | hg
    · have hy : |k * lr y - (j * lr x - z)| ≤ δ := by
        rw [abs_sub_comm, sub_right_comm]
        exact h
      rw [ite_eq_left ⟨hy, (le_div_iff₀ hA).mpr hg⟩]
      split <;> norm_num
    · have hx : |j * lr x - (k * lr y + z)| ≤ δ := by rwa [← sub_sub]
      rw [add_comm, ite_eq_left ⟨hx, (le_div_iff₀ hB).mpr hg⟩]
      split <;> norm_num
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

/-- Summing both directions gives an additive logarithmic loss. -/
theorem two_ratios_le {X Y U V j k z δ : ℝ}
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hδ : 0 ≤ δ) :
    (((ratios X Y ×ˢ ratios U V).filter fun p =>
      |j * lr p.1 - k * lr p.2 - z| ≤ δ).card : ℝ) ≤
      Real.sqrt (X * Y * U * V) * (2 + Real.log X + Real.log U) +
        4 * δ * (X * Y * U * V) := by
  let A := Real.sqrt (X * Y)
  let B := Real.sqrt (U * V)
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hB : 0 < B := Real.sqrt_pos.2 (by positivity)
  have ha : A^2 = X * Y := Real.sq_sqrt (by positivity)
  have hb : B^2 = U * V := Real.sq_sqrt (by positivity)
  have hsqrt : Real.sqrt (X * Y * U * V) = A * B := by
    rw [mul_assoc (X * Y) U V, Real.sqrt_mul (by positivity)]
  have hxy := charge_sum hX hY hU hV hA hB ha hk hδ (fun x => j * lr x - z)
  have hyx := charge_sum hU hV hX hY hB hA hb hj hδ (fun y => k * lr y + z)
  rw [← sum_boole, sum_product, hsqrt]
  calc
    _ ≤ ∑ x ∈ ratios X Y, ∑ y ∈ ratios U V,
        (charge A B k (j * lr x - z) δ x y + charge B A j (k * lr y + z) δ y x) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => charge_cover hA hB j k z δ x y
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (s := ratios X Y) (t := ratios U V)
        (f := fun x y => charge B A j (k * lr y + z) δ y x)]
      exact (add_le_add hxy hyx).trans (le_of_eq (by ring))

theorem two_ratios :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y U V j k z δ : ℝ,
      1 ≤ X → 1 ≤ Y → 1 ≤ U → 1 ≤ V → 1 ≤ j → 1 ≤ k → 0 ≤ δ →
      (((ratios X Y ×ˢ ratios U V).filter fun p =>
        |j * lr p.1 - k * lr p.2 - z| ≤ δ).card : ℝ) ≤
        C * (Real.sqrt (X * Y * U * V) * (1 + Real.log X) * (1 + Real.log U) +
          δ * (X * Y * U * V)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro X Y U V j k z δ hX hY hU hV hj hk hδ
  refine (two_ratios_le (z := z) hX hY hU hV hj hk hδ).trans ?_
  have hx := Real.log_nonneg hX
  have hu := Real.log_nonneg hU
  have hc : 2 + Real.log X + Real.log U ≤ 4 * (1 + Real.log X) * (1 + Real.log U) := by
    nlinarith only [hx, hu, mul_nonneg hx hu]
  have h := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg (X * Y * U * V))
  linarith only [h]

end Chan.Cubic
