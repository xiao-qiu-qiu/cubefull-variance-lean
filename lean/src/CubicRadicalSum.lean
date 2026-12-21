import CubicRadicalPhase
import CubicLogSum

/-!
# Uniform prefix estimates for the radical phase

The outer portions split once more at the change of monotonicity of the
first derivative. If the middle portion is nonempty, the correction term
forces A to be small enough to pay for this short portion by counting.
-/

noncomputable section
open Finset
namespace Chan.Cubic.Radical
open Chan.Transition

variable {t P A D : ℝ} {a b : ℕ}

private lemma piece (h : Large t P A D)
    (ha : t ^ 22 / 2 ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 3 * t ^ 22)
    (q : ℝ → Prop) [DecidablePred q]
    (hc : ∀ x y z, q x → q z → x ≤ y → y ≤ z → q y)
    (hs : (∀ x, q x → x ≤ D - A * t ^ 20) ∨ (∀ x, q x → D + A * t ^ 20 ≤ x))
    (hm : (∀ x, q x → x ≤ 3 * D) ∨ (∀ x, q x → 3 * D ≤ x)) :
    ‖∑ n ∈ Icc a b with q (A * (n : ℕ)), exponential (phase A D n)‖ ≤
      1 / (A / (12 * t ^ 13)) := by
  let S := (Icc a b).filter fun n : ℕ => q (A * n)
  change ‖∑ n ∈ S, exponential (phase A D n)‖ ≤ 1 / (A / (12 * t ^ 13))
  have ht := h.tpos
  have hA := h.pos
  rcases S.eq_empty_or_nonempty with hempty | hn
  · rw [hempty, sum_empty, norm_zero]
    positivity
  let i := S.min' hn
  let j := S.max' hn
  obtain ⟨hi, hiq⟩ := mem_filter.mp (show i ∈ S from S.min'_mem hn)
  obtain ⟨hj, hjq⟩ := mem_filter.mp (show j ∈ S from S.max'_mem hn)
  have hq (x : ℝ) (hx : x ∈ Set.Icc (i : ℝ) j) : q (A * x) :=
    hc _ _ _ hiq hjq (mul_le_mul_of_nonneg_left hx.1 hA.le)
      (mul_le_mul_of_nonneg_left hx.2 hA.le)
  have hl := (mem_Icc.mp hi).1
  have hr := (mem_Icc.mp hj).2
  have he : S = Icc i j := by
    refine Subset.antisymm (fun n hmem =>
      mem_Icc.mpr ⟨S.min'_le n hmem, S.le_max' n hmem⟩) ?_
    intro n hmem
    obtain ⟨hi', hj'⟩ := mem_Icc.mp hmem
    exact mem_filter.mpr ⟨Icc_subset_Icc hl hr hmem,
      hq _ ⟨Nat.cast_le.mpr hi', Nat.cast_le.mpr hj'⟩⟩
  rw [he]
  exact strip h (Set.Icc_subset_Icc (ha.trans (Nat.cast_le.mpr hl))
    ((Nat.cast_le.mpr hr).trans hb))
    (hs.imp (fun h x hx => h _ (hq x hx)) (fun h x hx => h _ (hq x hx)))
    (hm.imp (fun h x hx => h _ (hq x hx)) (fun h x hx => h _ (hq x hx)))

private lemma side (h : Large t P A D)
    (ha : t ^ 22 / 2 ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 3 * t ^ 22)
    (q : ℝ → Prop) [DecidablePred q]
    (hc : ∀ x y z, q x → q z → x ≤ y → y ≤ z → q y)
    (hs : (∀ x, q x → x ≤ D - A * t ^ 20) ∨ (∀ x, q x → D + A * t ^ 20 ≤ x)) :
    ‖∑ n ∈ Icc a b with q (A * (n : ℕ)), exponential (phase A D n)‖ ≤
      2 * (1 / (A / (12 * t ^ 13))) := by
  rw [← sum_filter_add_sum_filter_not _ (fun n : ℕ => A * n ≤ 3 * D), two_mul]
  simp only [filter_filter]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact piece h ha hb (fun x => q x ∧ x ≤ 3 * D)
      (fun x y z hx hz hxy hyz => ⟨hc x y z hx.1 hz.1 hxy hyz, hyz.trans hz.2⟩)
      (hs.imp (fun h x hx => h x hx.1) (fun h x hx => h x hx.1)) (Or.inl (fun _ hx => hx.2))
  · exact piece h ha hb (fun x => q x ∧ ¬ x ≤ 3 * D)
      (fun x y z hx hz hxy hyz => ⟨hc x y z hx.1 hz.1 hxy hyz, fun hy => hx.2 (hxy.trans hy)⟩)
      (hs.imp (fun h x hx => h x hx.1) (fun h x hx => h x hx.1))
      (Or.inr (fun _ hx => le_of_not_ge hx.2))

lemma count_bound (A D : ℝ) (s : Finset ℕ) :
    ‖∑ n ∈ s, exponential (phase A D n)‖ ≤ (s.card : ℝ) := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [KusminLandau.norm_exponential]

private lemma middle (h : Large t P A D) (ha : t ^ 22 / 2 ≤ (a : ℝ))
    {s : Finset ℕ} (hs : ∀ n ∈ s, a ≤ n ∧ D - A * t ^ 20 ≤ A * n ∧ A * n ≤ D + A * t ^ 20) :
    A * t ^ 9 * ‖∑ n ∈ s, exponential (phase A D n)‖ ≤ 12 * P * t ^ 22 := by
  have ht := h.tpos
  have hA := h.pos
  have hP := zero_lt_one.trans_le h.one
  refine (mul_le_mul_of_nonneg_left (count_bound _ _ _) (by positivity)).trans ?_
  rcases s.eq_empty_or_nonempty with rfl | hn
  · rw [card_empty, Nat.cast_zero, mul_zero]
    positivity
  let i := s.min' hn
  let j := s.max' hn
  obtain ⟨hi, hl, hu⟩ := hs i (s.min'_mem hn)
  have hj := (hs j (s.max'_mem hn)).2.2
  have h20 : 4 * t ^ 20 ≤ t ^ 22 := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h.two 2)
      (pow_pos ht 20).le
    linarith only [hh]
  have hsize : A * t ^ 9 ≤ 4 * P * t ^ 2 := by
    have hi' := ha.trans (Nat.cast_le.mpr hi)
    apply (mul_le_mul_iff_left₀ (pow_pos ht 13)).mp
    linarith only [mul_le_mul_of_nonneg_left hi' hA.le, hu,
      mul_le_mul_of_nonneg_left h20 hA.le, (le_abs_self D).trans h.correction]
  have hcard : (s.card : ℝ) ≤ 3 * t ^ 20 := by
    have hw : (j : ℝ) - i ≤ 2 * t ^ 20 := by
      apply (mul_le_mul_iff_right₀ hA).mp
      linarith only [hl, hj]
    have hsub : s ⊆ Icc i j := fun n hm => mem_Icc.mpr ⟨s.min'_le _ hm, s.le_max' _ hm⟩
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    have hij : i ≤ j := s.min'_le_max' hn
    rw [Nat.card_Icc, Nat.cast_sub (hij.trans (Nat.le_succ j)), Nat.cast_succ]
    linarith only [hw, one_le_pow₀ (show 1 ≤ t by linarith [h.two]) (n := 20)]
  exact (mul_le_mul hsize hcard (by positivity) (by positivity)).trans_eq (by ring)

private lemma large_sum (h : Large t P A D)
    (ha : t ^ 22 / 2 ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 3 * t ^ 22) :
    A * t ^ 9 * ‖∑ n ∈ Icc a b, exponential (phase A D n)‖ ≤
      (48 + 12 * P) * t ^ 22 := by
  have ht := h.tpos
  have hA := h.pos
  let left (x : ℝ) := x ≤ D - A * t ^ 20
  let right (x : ℝ) := D + A * t ^ 20 ≤ x
  let s := (Icc a b).filter fun n : ℕ => ¬ left (A * n)
  have hleft := side h ha hb left (fun _ _ _ _ hz _ hyz => hyz.trans hz)
    (Or.inl (fun _ hx => hx))
  have hright := side h ha hb (fun x => ¬ left x ∧ right x)
    (fun _ _ _ hx _ hxy _ => ⟨fun hy => hx.1 (hxy.trans hy), le_trans hx.2 hxy⟩)
    (Or.inr (fun _ hx => hx.2))
  have hm := middle (s := s.filter fun n : ℕ => ¬ right (A * n)) h ha (by
    intro n hn
    obtain ⟨hs, hr⟩ := mem_filter.mp hn
    obtain ⟨hn', hl⟩ := mem_filter.mp hs
    exact ⟨(mem_Icc.mp hn').1, le_of_not_ge hl, le_of_not_ge hr⟩)
  have he : A * t ^ 9 * (2 * (1 / (A / (12 * t ^ 13)))) = 24 * t ^ 22 := by
    field_simp
    ring
  rw [← sum_filter_add_sum_filter_not _ (fun n : ℕ => left (A * n)),
    ← sum_filter_add_sum_filter_not s (fun n : ℕ => right (A * n))]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  have hr : ‖∑ n ∈ s with right (A * (n : ℕ)), exponential (phase A D n)‖ ≤
      2 * (1 / (A / (12 * t ^ 13))) := by
    simpa only [s, filter_filter] using hright
  have hc : 0 ≤ A * t ^ 9 := by positivity
  refine (add_le_add ((mul_le_mul_of_nonneg_left hleft hc).trans_eq he)
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) hc)).trans ?_
  rw [mul_add]
  exact (add_le_add le_rfl (add_le_add
    ((mul_le_mul_of_nonneg_left hr hc).trans_eq he) hm)).trans_eq (by ring)

private lemma large_signed (ht : 16 * P ≤ t) (hP : 1 ≤ P)
    (hA : |A| ≤ P * t ^ 5) (hD : |D| ≤ P * t ^ 15)
    (ha : t ^ 22 / 2 ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 3 * t ^ 22) :
    |A| * t ^ 9 * ‖∑ n ∈ Icc a b, exponential (phase A D n)‖ ≤
      (48 + 12 * P) * t ^ 22 := by
  rcases lt_trichotomy 0 A with hp | he | hn
  · rw [abs_of_pos hp] at hA ⊢
    exact large_sum ⟨hP, ht, hp, hA, hD⟩ ha hb
  · rw [← he, abs_zero, zero_mul, zero_mul]
    have h₀ := zero_lt_one.trans_le hP
    positivity
  · rw [abs_of_neg hn] at hA ⊢
    have hh := large_sum (show Large t P (-A) (-D) from
      ⟨hP, ht, neg_pos.mpr hn, hA, by rwa [abs_neg]⟩) ha hb
    have he (x : ℝ) : phase (-A) (-D) x = -phase A D x := by unfold phase; ring
    simpa only [he, exp_neg, ← map_sum, Complex.norm_conj] using hh

def phaseCost (P : ℝ) := 51 + 12 * P + 3 * P * (16 * P) ^ 14

lemma phaseCost_pos (hP : 1 ≤ P) : 0 < phaseCost P := by
  have hp := zero_lt_one.trans_le hP
  unfold phaseCost
  positivity

/-- A prefix estimate with a regularized reciprocal of the leading coefficient.
It includes small scales, vanishing leading coefficients and all stationary points. -/
theorem phase_sum (ht : 1 ≤ t) (hP : 1 ≤ P)
    (hA : |A| ≤ P * t ^ 5) (hD : |D| ≤ P * t ^ 15)
    (ha : t ^ 22 / 2 ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 3 * t ^ 22) :
    (1 + |A| * t ^ 9) * ‖∑ n ∈ Icc a b, exponential (phase A D n)‖ ≤
      phaseCost P * t ^ 22 := by
  have hp := zero_lt_one.trans_le hP
  have ht' := zero_lt_one.trans_le ht
  have ha' : 1 ≤ a := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ha)
  have hc : (Icc a b).card ≤ b := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
      card_le_card (Icc_subset_Icc ha' (le_refl b))
  have hc' := (count_bound A D (Icc a b)).trans ((Nat.cast_le.mpr hc).trans hb)
  unfold phaseCost
  rcases le_or_gt (16 * P) t with hlarge | hsmall
  · rw [add_mul, one_mul]
    refine (add_le_add hc' (large_signed hlarge hP hA hD ha hb)).trans ?_
    linarith only [show 0 ≤ 3 * P * (16 * P) ^ 14 * t ^ 22 by positivity]
  · have hweight : |A| * t ^ 9 ≤ P * (16 * P) ^ 14 := by
      refine (mul_le_mul_of_nonneg_right hA (pow_pos ht' 9).le).trans ?_
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.le hsmall.le 14) hp.le
    refine (mul_le_mul (add_le_add le_rfl hweight) hc' (norm_nonneg _) (by positivity)).trans ?_
    linarith only [show 0 ≤ (48 + 12 * P) * t ^ 22 by positivity]

end Chan.Cubic.Radical
