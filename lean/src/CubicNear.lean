import CubicCount
import CubicRatios

/-!
# Near pairs of distinct cube-full frequencies

Positive harmonics put both frequencies above the reciprocal of the largest
period. This controls logarithmic differences at every distance. For low
harmonics a nonzero integer determinant also bounds the gcd of the two
fourth-power coordinates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
open Finset
namespace Chan.Cubic.Cross

/-- The base set can be any subset of this rectangle. -/
structure Frame (P B D : ℝ) (S : Finset Base) : Prop where
  ppos : 0 < P
  b_one : 1 ≤ B
  d_one : 1 ≤ D
  mem : ∀ i ∈ S, good i.1 i.2 ∧ base i ≤ P ∧ (i.1 : ℝ) ≤ B ∧ (i.2 : ℝ) ≤ D

/-- The three pairs are the harmonic indices and the two bases. -/
abbrev Point := Base × Base × Base

def gap (p : Point) : ℝ :=
  |(p.1.1 : ℝ) / base p.2.1 - (p.1.2 : ℝ) / base p.2.2|

def off (S : Finset Base) (X Y : ℝ) : Finset Point :=
  (ratios X Y ×ˢ (S ×ˢ S)).filter fun p => 0 < gap p

def near (S : Finset Base) (X Y δ : ℝ) : Finset Point :=
  (off S X Y).filter fun p => gap p ≤ δ

private def fourth (p : Point) : Base := (p.2.1.1, p.2.2.1)

private def fifth (p : Point) : Base := (p.2.2.2, p.2.1.2)

variable {P B D X Y δ : ℝ} {S : Finset Base}

lemma mem_near {p : Point} : p ∈ near S X Y δ ↔
    p.1 ∈ ratios X Y ∧ p.2.1 ∈ S ∧ p.2.2 ∈ S ∧ 0 < gap p ∧ gap p ≤ δ := by
  simp only [near, off, mem_filter, mem_product, and_assoc]

private lemma log_diff_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hyP : 1 ≤ y * P) (hδ : 0 ≤ δ) (hd : x - y ≤ δ) :
    Real.log x - Real.log y ≤ δ * P := by
  rw [← Real.log_div hx.ne' hy.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith only [hd, mul_le_mul_of_nonneg_left hyP hδ]

private lemma log_freq {m : ℕ} {i : Base} (hm : 1 ≤ m) (hi : good i.1 i.2) :
    3 * Real.log ((m : ℝ) / base i) =
      3 * Real.log m - 4 * Real.log i.1 - 5 * Real.log i.2 := by
  have hb : 0 < (i.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi.1.ne_zero)
  have hc : 0 < (i.2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi.2.1.ne_zero)
  rw [Real.log_div (by positivity) (base_pos hi).ne', base, period,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hb, Real.log_rpow hc]
  ring

private lemma freq_lower {m : ℕ} {i : Base} (hm : 1 ≤ m) (hi : good i.1 i.2)
    (hp : base i ≤ P) : 1 ≤ (m : ℝ) / base i * P := by
  have hd := base_pos hi
  calc
    _ ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    _ = (m : ℝ) / base i * base i := (div_mul_cancel₀ _ hd.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

private lemma near_log (h : Frame P B D S) {p : Point} (hp : p ∈ near S X Y δ) :
    p.1 ∈ ratios X Y ∧ fourth p ∈ ratios B B ∧ fifth p ∈ ratios D D ∧
    |4 * lr (fourth p) - 5 * lr (fifth p) - 3 * lr p.1| ≤ 3 * δ * P := by
  obtain ⟨hmn, hi, hj, hd, he⟩ := mem_near.mp hp
  obtain ⟨hm, _, hn, _⟩ := mem_ratios.mp hmn
  obtain ⟨gi, pi, bi, ci⟩ := h.mem _ hi
  obtain ⟨gj, pj, bj, cj⟩ := h.mem _ hj
  refine ⟨hmn, mem_ratios.mpr ⟨Nat.pos_of_ne_zero gi.1.ne_zero, bi,
    Nat.pos_of_ne_zero gj.1.ne_zero, bj⟩, mem_ratios.mpr
    ⟨Nat.pos_of_ne_zero gj.2.1.ne_zero, cj, Nat.pos_of_ne_zero gi.2.1.ne_zero, ci⟩, ?_⟩
  have hδ := hd.le.trans he
  have hx := div_pos (Nat.cast_pos.mpr hm : 0 < (p.1.1 : ℝ)) (base_pos gi)
  have hy := div_pos (Nat.cast_pos.mpr hn : 0 < (p.1.2 : ℝ)) (base_pos gj)
  obtain ⟨hl, hu⟩ := abs_le.mp he
  have hxy := log_diff_le hx hy (freq_lower hn gj pj) hδ hu
  have hyx := log_diff_le hy hx (freq_lower hm gi pi) hδ (by linarith only [hl])
  simp only [fourth, fifth, lr]
  rw [abs_le]
  constructor <;> linarith only [hxy, hyx, log_freq hm gi, log_freq hn gj]

private lemma dvd_gap {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) (hlt : a < b) :
    (d : ℝ) ≤ (b : ℝ) - a := by
  rw [← Nat.cast_sub hlt.le]
  exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hb ha))

private lemma determinant {m n : ℕ} {i j : Base}
    (hne : (m : ℝ) * base j ≠ (n : ℝ) * base i) :
    (i.1.gcd j.1 : ℝ)^4 ≤ |((m : ℝ) * base j)^3 - ((n : ℝ) * base i)^3| := by
  have hbase (l : Base) : 0 ≤ base l := by unfold base period; positivity
  have hcube : ((m : ℝ) * base j)^3 ≠ ((n : ℝ) * base i)^3 :=
    mt (pow_left_inj₀ (mul_nonneg (Nat.cast_nonneg _) (hbase j))
      (mul_nonneg (Nat.cast_nonneg _) (hbase i)) (by decide)).mp hne
  rw [mul_pow, mul_pow, base_cube, base_cube] at hcube ⊢
  have hnat : m^3 * (j.1^4 * j.2^5) ≠ n^3 * (i.1^4 * i.2^5) := by exact_mod_cast hcube
  have ha : i.1.gcd j.1 ^ 4 ∣ m^3 * (j.1^4 * j.2^5) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 4) _) _
  have hb : i.1.gcd j.1 ^ 4 ∣ n^3 * (i.1^4 * i.2^5) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 4) _) _
  rcases lt_or_gt_of_ne hnat with hlt | hgt
  · rw [abs_sub_comm]
    have h := dvd_gap ha hb hlt
    push_cast at h
    exact h.trans (le_abs_self _)
  · have h := dvd_gap hb ha hgt
    push_cast at h
    exact h.trans (le_abs_self _)

private lemma cube_gap {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxm : x ≤ M) (hym : y ≤ M) :
    |x^3 - y^3| ≤ |x - y| * (3 * M^2) := by
  rw [show x^3 - y^3 = (x - y) * (x^2 + x*y + y^2) by ring, abs_mul,
    abs_of_nonneg (show 0 ≤ x^2 + x*y + y^2 by positivity)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hxy : x * y ≤ M^2 := by rw [sq]; exact mul_le_mul hxm hym hy (hx.trans hxm)
  linarith only [hxy, pow_le_pow_left₀ hx hxm 2, pow_le_pow_left₀ hy hym 2]

/-- A fourth power divides the nonzero cubed cross difference. Only upper
bounds on the periods enter the estimate. -/
theorem gcd_fourth_bound {m n : ℕ} {i j : Base} {M : ℝ}
    (hi : good i.1 i.2) (hj : good j.1 j.2) (hpi : base i ≤ P) (hpj : base j ≤ P)
    (hm : (m : ℝ) ≤ M) (hn : (n : ℝ) ≤ M)
    (hne : 0 < |(m : ℝ) / base i - (n : ℝ) / base j|)
    (hd : |(m : ℝ) / base i - (n : ℝ) / base j| ≤ δ) :
    (i.1.gcd j.1 : ℝ)^4 ≤ 3 * δ * P^4 * M^2 := by
  have h₁ := base_pos hi
  have h₂ := base_pos hj
  have hp := h₁.le.trans hpi
  have hM := (Nat.cast_nonneg _).trans hm
  have hδ := hne.le.trans hd
  have hne' := mt (div_eq_div_iff h₁.ne' h₂.ne').mpr (sub_ne_zero.mp (abs_pos.mp hne))
  have hgap : |(m : ℝ) * base j - (n : ℝ) * base i| ≤ δ * P^2 := by
    rw [div_sub_div _ _ h₁.ne' h₂.ne', mul_comm (base i) (n : ℝ),
      abs_div, abs_of_pos (mul_pos h₁ h₂)] at hd
    refine ((div_le_iff₀ (mul_pos h₁ h₂)).mp hd).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hpi hpj h₂.le hp) hδ
  have hc := cube_gap (mul_nonneg (Nat.cast_nonneg m) h₂.le)
    (mul_nonneg (Nat.cast_nonneg n) h₁.le)
    (mul_le_mul hm hpj h₂.le hM) (mul_le_mul hn hpi h₁.le hM)
  calc
    _ ≤ _ := (determinant hne').trans hc
    _ ≤ δ * P^2 * (3 * (M * P)^2) := mul_le_mul_of_nonneg_right hgap (by positivity)
    _ = _ := by ring

private lemma point_ext {p q : Point} (hm : p.1 = q.1)
    (hb : fourth p = fourth q) (hc : fifth p = fifth q) : p = q := by
  obtain ⟨hb₁, hb₂⟩ := Prod.mk.inj hb
  obtain ⟨hc₂, hc₁⟩ := Prod.mk.inj hc
  exact Prod.ext hm (Prod.ext (Prod.ext hb₁ hc₁) (Prod.ext hb₂ hc₂))

private lemma fiber_bound {α β : Type} {s : Finset Point} {C : ℝ}
    (t : Finset α) (r : α → Finset β) (f : Point → α) (g : Point → β)
    (hmem : ∀ p ∈ s, f p ∈ t ∧ g p ∈ r (f p))
    (hinj : ∀ p q, f p = f q → g p = g q → p = q)
    (hr : ∀ a, ((r a).card : ℝ) ≤ C) : (s.card : ℝ) ≤ (t.card : ℝ) * C := by
  have hs : s.card ≤ (t.sigma r).card := by
    apply card_le_card_of_injOn (fun p => ⟨f p, g p⟩)
    · exact fun p hp => mem_sigma.mpr (hmem p hp)
    · intro p _ q _ he
      exact hinj p q (congrArg Sigma.fst he) (congrArg (fun x : Σ _ : α, β => x.2) he)
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [card_sigma, Nat.cast_sum]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := t) (fun a _ => hr a)

/-- Fix the harmonics and count both base ratios simultaneously. -/
theorem minor_count (h : Frame P B D S) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hδ : 0 ≤ δ) :
    ((near S X Y δ).card : ℝ) ≤ X * Y *
      (B * D * (2 + Real.log B + Real.log D) + 12 * δ * P * (B * D)^2) := by
  have hb := h.b_one
  have hd := h.d_one
  have hp := h.ppos
  let r (a : Base) := (ratios B B ×ˢ ratios D D).filter fun v =>
    |4 * lr v.1 - 5 * lr v.2 - 3 * lr a| ≤ 3 * δ * P
  have hc := fiber_bound (s := near S X Y δ) (ratios X Y) r
    Prod.fst (fun p => (fourth p, fifth p))
    (by
      intro p hm
      obtain ⟨ha, hu, hv, he⟩ := near_log h hm
      exact ⟨ha, mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, he⟩⟩)
    (fun _ _ ha hv => point_ext ha (congrArg Prod.fst hv) (congrArg Prod.snd hv))
    (fun a => two_ratios_le (z := 3 * lr a) hb hb hd hd (by norm_num) (by norm_num)
      (by positivity))
  have hs : Real.sqrt (B * B * D * D) = B * D := by
    rw [show B * B * D * D = (B * D)^2 by ring, Real.sqrt_sq (by positivity)]
  rw [hs] at hc
  have hl := Real.log_nonneg hb
  have hl' := Real.log_nonneg hd
  refine hc.trans ?_
  refine (mul_le_mul_of_nonneg_right (card_ratios_le (zero_le_one.trans hX)
    (zero_le_one.trans hY)) (by positivity)).trans_eq ?_
  ring

/-- Fix the fifth-power coordinates and compare the harmonic ratio with
the fourth-power ratio. The harmonic indices can have different heights. -/
theorem high_count (h : Frame P B D S) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hδ : 0 ≤ δ) :
    ((near S X Y δ).card : ℝ) ≤ D^2 * B * Real.sqrt (X * Y) *
      (2 + Real.log B + Real.log X) + X * Y * (12 * δ * P * (B * D)^2) := by
  have hb := h.b_one
  have hd := h.d_one
  have hp := h.ppos
  let r (c : Base) := (ratios B B ×ˢ ratios X Y).filter fun v =>
    |4 * lr v.1 - 3 * lr v.2 - 5 * lr c| ≤ 3 * δ * P
  have hc := fiber_bound (s := near S X Y δ) (ratios D D) r
    fifth (fun p => (fourth p, p.1))
    (by
      intro p hm
      obtain ⟨ha, hu, hv, he⟩ := near_log h hm
      refine ⟨hv, mem_filter.mpr ⟨mem_product.mpr ⟨hu, ha⟩, ?_⟩⟩
      simpa only [sub_right_comm (4 * lr (fourth p)) (5 * lr (fifth p))] using he)
    (fun _ _ hv he => point_ext (congrArg Prod.snd he) (congrArg Prod.fst he) hv)
    (fun c => two_ratios_le (z := 5 * lr c) hb hb hX hY (by norm_num) (by norm_num)
      (by positivity))
  have hs : Real.sqrt (B * B * X * Y) = B * Real.sqrt (X * Y) := by
    rw [mul_assoc (B * B) X Y, ← sq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hs] at hc
  have hl := Real.log_nonneg hb
  have hl' := Real.log_nonneg hX
  refine hc.trans ?_
  refine (mul_le_mul_of_nonneg_right (card_ratios_le (zero_le_one.trans hd)
    (zero_le_one.trans hd)) (by positivity)).trans_eq ?_
  ring

/-- For low harmonics fix both indices and both fifth-power coordinates.
The fourth-power gcd is bounded by the determinant before counting slopes. -/
theorem low_count (h : Frame P B D S) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hδ : 0 ≤ δ)
    {M G : ℝ} (hXM : X ≤ M) (hYM : Y ≤ M) (hG : 0 ≤ G)
    (hdet : 3 * δ * P^4 * M^2 ≤ G^4) :
    ((near S X Y δ).card : ℝ) ≤ X * Y * (D^2 * G + 6 * δ * P * (B * D)^2) := by
  have hb := h.b_one
  have hd := h.d_one
  have hp := h.ppos
  let r (q : Base × Base) := (ratios B B).filter fun b =>
    |4 * lr b - (5 * lr q.2 + 3 * lr q.1)| ≤ 3 * δ * P ∧ (b.1.gcd b.2 : ℝ) ≤ G
  have hc := fiber_bound (s := near S X Y δ) (ratios X Y ×ˢ ratios D D) r
    (fun p => (p.1, fifth p)) fourth
    (by
      intro p hm
      obtain ⟨ha, hu, hv, he⟩ := near_log h hm
      refine ⟨mem_product.mpr ⟨ha, hv⟩, mem_filter.mpr ⟨hu, ?_, ?_⟩⟩
      · simpa only [sub_sub] using he
      · obtain ⟨_, hi, hj, hne, hle⟩ := mem_near.mp hm
        obtain ⟨gi, pi, _⟩ := h.mem _ hi
        obtain ⟨gj, pj, _⟩ := h.mem _ hj
        obtain ⟨_, hx, _, hy⟩ := mem_ratios.mp ha
        exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hG (by decide : (4 : ℕ) ≠ 0)).mp
          ((gcd_fourth_bound gi gj pi pj (hx.trans hXM) (hy.trans hYM) hne hle).trans hdet))
    (fun _ _ he hu => point_ext (Prod.mk.inj he).1 hu (Prod.mk.inj he).2)
    (fun q => one_ratio_le (z := 5 * lr q.2 + 3 * lr q.1) hb hb (by norm_num)
      (by positivity) hG)
  rw [card_product, Nat.cast_mul] at hc
  have hs := mul_le_mul (card_ratios_le (zero_le_one.trans hX) (zero_le_one.trans hY))
    (card_ratios_le (zero_le_one.trans hd) (zero_le_one.trans hd))
    (Nat.cast_nonneg _) (by positivity)
  refine hc.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_)
  ring

end Chan.Cubic.Cross
