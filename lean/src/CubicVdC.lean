import TransKL
import Mathlib.Data.Int.Interval

/-!
# First and second derivative tests for lattice sums

The interval is closed and its length in the estimates is its cardinality.
For a derivative increasing at rate at least μ, group the lattice points by
the integer part of the derivative shifted by √μ. In each group there is
one short interval near an integer and one Kusmin–Landau interval.
-/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chan.Cubic
open Chan.Transition

variable {a b : ℕ} {f f' f'' : ℝ → ℝ} {k : ℤ} {δ μ K : ℝ}

private lemma norm_neg_phase (s : Finset ℕ) (f : ℝ → ℝ) :
    ‖∑ n ∈ s, exponential (-f n)‖ = ‖∑ n ∈ s, exponential (f n)‖ := by
  have he (x : ℝ) : exponential (-x) = conj (exponential x) := by
    simp [exponential, ← Complex.exp_conj, map_ofNat]
  simp_rw [he]
  rw [← map_sum, Complex.norm_conj]

private lemma first_increasing (hδ : 0 < δ)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) b, HasDerivAt f (f' x) x)
    (hm : MonotoneOn f' (Set.Icc (a : ℝ) b))
    (hs : ∀ x ∈ Set.Icc (a : ℝ) b, f' x ∈ Set.Icc ((k : ℝ) + δ) (k + 1 - δ)) :
    ‖∑ n ∈ Icc a b, exponential (f n)‖ ≤ 1 / δ := by
  rcases lt_or_ge b a with hab | hab
  · rw [Icc_eq_empty_of_lt hab, sum_empty, norm_zero]
    positivity
  -- Use a mean value point on each step, with b itself as the terminal sample.
  have sample (n : ℕ) (hn : n ∈ Icc a b) : ∃ x ∈ Set.Icc (a : ℝ) b,
      (n : ℝ) ≤ x ∧ x ≤ n + 1 ∧ (n < b → f (n + 1 : ℕ) - f n = f' x) := by
    obtain ⟨han, hnb⟩ := mem_Icc.mp hn
    rcases hnb.eq_or_lt with rfl | hlt
    · exact ⟨n, ⟨Nat.cast_le.mpr han, le_rfl⟩, le_rfl,
        le_add_of_nonneg_right zero_le_one, fun h => (lt_irrefl _ h).elim⟩
    have hsub : Set.Icc (n : ℝ) (n + 1) ⊆ Set.Icc (a : ℝ) b :=
      Set.Icc_subset_Icc (Nat.cast_le.mpr han) (by exact_mod_cast Nat.succ_le_of_lt hlt)
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f f'
      (show (n : ℝ) < n + 1 by linarith)
      (fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (hsub (Set.Ioo_subset_Icc_self ht)))
    rw [add_sub_cancel_left, div_one] at he
    exact ⟨x, hsub (Set.Ioo_subset_Icc_self hx), hx.1.le, hx.2.le,
      fun _ => by simpa only [Nat.cast_add, Nat.cast_one] using he.symm⟩
  choose! u hu hlo hhi hinc using sample
  let θ (n : ℕ) := f' (u n) - k
  have hθ (n : ℕ) (hn : n ∈ Icc a b) : θ n ∈ Set.Icc δ (1 - δ) := by
    obtain ⟨hl, hr⟩ := hs _ (hu n hn)
    unfold θ
    constructor <;> linarith
  have hmono : MonotoneOn θ (Icc a b : Finset ℕ) := by
    intro i hi j hj hij
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    have hgap : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    have hordered := (hhi i hi).trans (hgap.trans (hlo j hj))
    exact sub_le_sub (hm (hu i hi) (hu j hj) hordered) le_rfl
  have hstep (n : ℕ) (hn : n ∈ Ico a b) :
      exponential (θ n) * exponential (f n) = exponential (f (n + 1 : ℕ)) := by
    unfold θ
    rw [← hinc n (Ico_subset_Icc_self hn) (mem_Ico.mp hn).2]
    exact KusminLandau.exponential_step _ _ _
  simpa only [one_mul, zero_mul, add_zero] using
    KusminLandau.sum_le hab hδ (le_refl (0 : ℝ)) (fun _ => 1)
      (fun n => exponential (f n)) θ (by simp) (by simp)
      (fun _ => KusminLandau.norm_exponential _) hθ hmono hstep

/-- First derivative test in any translate of the unit strip, in either direction. -/
theorem vdc_first (hδ : 0 < δ)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) b, HasDerivAt f (f' x) x)
    (hm : MonotoneOn f' (Set.Icc (a : ℝ) b) ∨ AntitoneOn f' (Set.Icc (a : ℝ) b))
    (hs : ∀ x ∈ Set.Icc (a : ℝ) b, f' x ∈ Set.Icc ((k : ℝ) + δ) (k + 1 - δ)) :
    ‖∑ n ∈ Icc a b, exponential (f n)‖ ≤ 1 / δ := by
  rcases hm with h | h
  · exact first_increasing hδ hf h hs
  rw [← norm_neg_phase]
  refine first_increasing (f := fun x => -f x) (f' := fun x => -f' x) (k := -k - 1)
    hδ (fun x hx => (hf x hx).neg) (fun _ hx _ hy hxy => neg_le_neg (h hx hy hxy)) ?_
  intro x hx
  obtain ⟨hl, hr⟩ := hs x hx
  push_cast
  constructor <;> linarith

private lemma real_mem {n : ℕ} (hn : n ∈ Icc a b) : (n : ℝ) ∈ Set.Icc (a : ℝ) b :=
  ⟨Nat.cast_le.mpr (mem_Icc.mp hn).1, Nat.cast_le.mpr (mem_Icc.mp hn).2⟩

private lemma real_card (hab : a ≤ b) :
    ((Icc a b).card : ℝ) = (b : ℝ) + 1 - a := by
  rw [Nat.card_Icc, Nat.cast_sub (hab.trans (Nat.le_succ b)), Nat.cast_succ]

private lemma sum_le_count (s : Finset ℕ) (f : ℝ → ℝ) :
    ‖∑ n ∈ s, exponential (f n)‖ ≤ (s.card : ℝ) := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [KusminLandau.norm_exponential]

/-- A derivative window of width 2δ at speed at least δ² contains at most 3/δ samples. -/
private lemma near_integer {s : Finset ℕ} (hδ : 0 < δ) (hsmall : δ ≤ 1)
    (hgap : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → δ ^ 2 * ((j : ℝ) - i) ≤ 2 * δ) :
    ‖∑ n ∈ s, exponential (f n)‖ ≤ 3 / δ := by
  apply (sum_le_count s f).trans
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp only [card_empty, Nat.cast_zero]
    positivity
  let i := s.min' h
  let j := s.max' h
  have hij : i ≤ j := s.min'_le_max' h
  have hwidth : δ * ((j : ℝ) - i) ≤ 2 := by
    apply (mul_le_mul_iff_right₀ hδ).mp
    linarith only [hgap i (s.min'_mem h) j (s.max'_mem h) hij]
  have hsub : s ⊆ Icc i j := fun n hn =>
    mem_Icc.mpr ⟨s.min'_le n hn, s.le_max' n hn⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [real_card hij, le_div_iff₀ hδ]
  linarith only [hwidth, hsmall]

/-- The preimage of a half-open strip is a lattice interval. Its real hull remains
in the same strip, including both of the extreme samples. -/
private lemma away_from_integer {s : Finset ℕ} (hδ : 0 < δ)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) b, HasDerivAt f (f' x) x)
    (hm : MonotoneOn f' (Set.Icc (a : ℝ) b))
    (hs : ∀ n, n ∈ s ↔ n ∈ Icc a b ∧ (k : ℝ) + δ ≤ f' n ∧ f' n < k + 1 - δ) :
    ‖∑ n ∈ s, exponential (f n)‖ ≤ 1 / δ := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · rw [sum_empty, norm_zero]
    positivity
  let i := s.min' h
  let j := s.max' h
  obtain ⟨hi, hl, _⟩ := (hs i).mp (s.min'_mem h)
  obtain ⟨hj, _, hr⟩ := (hs j).mp (s.max'_mem h)
  have hsub : Set.Icc (i : ℝ) j ⊆ Set.Icc (a : ℝ) b :=
    Set.Icc_subset_Icc (real_mem hi).1 (real_mem hj).2
  have strip (x : ℝ) (hx : x ∈ Set.Icc (i : ℝ) j) :
      (k : ℝ) + δ ≤ f' x ∧ f' x < k + 1 - δ :=
    ⟨hl.trans (hm (real_mem hi) (hsub hx) hx.1),
      (hm (hsub hx) (real_mem hj) hx.2).trans_lt hr⟩
  have heq : s = Icc i j := by
    refine Subset.antisymm (fun n hn => mem_Icc.mpr ⟨s.min'_le n hn, s.le_max' n hn⟩) ?_
    intro n hn
    exact (hs n).mpr ⟨Icc_subset_Icc (mem_Icc.mp hi).1 (mem_Icc.mp hj).2 hn,
      strip _ (real_mem hn)⟩
  rw [heq]
  exact first_increasing (k := k) hδ (fun x hx => hf x (hsub hx)) (hm.mono hsub)
    (fun x hx => ⟨(strip x hx).1, (strip x hx).2.le⟩)

private lemma one_strip (hδ : 0 < δ) (hsmall : δ ≤ 1)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) b, HasDerivAt f (f' x) x)
    (hm : MonotoneOn f' (Set.Icc (a : ℝ) b))
    (hgap : ∀ x ∈ Set.Icc (a : ℝ) b, ∀ y ∈ Set.Icc (a : ℝ) b,
      x ≤ y → δ ^ 2 * (y - x) ≤ f' y - f' x) (k : ℤ) :
    ‖∑ n ∈ Icc a b with ⌊f' (n : ℕ) + δ⌋ = k, exponential (f n)‖ ≤ 4 / δ := by
  let s := (Icc a b).filter fun n : ℕ => ⌊f' n + δ⌋ = k
  let p (n : ℕ) := (k : ℝ) + δ ≤ f' n
  have hfar : ‖∑ n ∈ s with p n, exponential (f n)‖ ≤ 1 / δ := by
    apply away_from_integer (k := k) hδ hf hm
    intro n
    simp only [s, p, mem_filter, Int.floor_eq_iff]
    exact ⟨fun ⟨⟨hn, _, hu⟩, hl⟩ => ⟨hn, hl, by linarith⟩,
      fun ⟨hn, hl, hu⟩ => ⟨⟨hn, by linarith, by linarith⟩, hl⟩⟩
  have hnear : ‖∑ n ∈ s with ¬p n, exponential (f n)‖ ≤ 3 / δ := by
    apply near_integer hδ hsmall
    intro i hi j hj hij
    simp only [s, p, mem_filter, Int.floor_eq_iff, not_le] at hi hj
    exact (hgap _ (real_mem hi.1.1) _ (real_mem hj.1.1) (Nat.cast_le.mpr hij)).trans
      (by linarith only [hi.1.2.1, hj.2])
  rw [← sum_filter_add_sum_filter_not s p]
  exact (norm_add_le _ _).trans ((add_le_add hfar hnear).trans_eq (by ring))

private lemma strip_count {u v : ℝ} (huv : u ≤ v) (δ : ℝ) :
    ((Icc ⌊u + δ⌋ ⌊v + δ⌋).card : ℝ) ≤ v - u + 2 := by
  have hl := Int.floor_mono (add_le_add_left huv δ)
  have hc := Int.card_Icc_of_le _ _ (hl.trans (le_add_of_nonneg_right zero_le_one))
  have he := congrArg (fun z : ℤ => (z : ℝ)) hc
  push_cast at he
  linarith only [he, Int.floor_le (v + δ), Int.lt_floor_add_one (u + δ)]

private lemma strip_cost {N : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K) (hN : 0 ≤ N) :
    (K * δ ^ 2 * N + 2) * (4 / δ) ≤ 8 * K * (N * δ + 1 / δ) := by
  have hpos : 0 ≤ K * (N * δ) := mul_nonneg (zero_le_one.trans hK) (by positivity)
  have hu : 1 / δ ≤ K * (1 / δ) := le_mul_of_one_le_left (by positivity) hK
  calc
    _ = 4 * (K * (N * δ)) + 8 * (1 / δ) := by field_simp; ring
    _ ≤ _ := by linarith only [hpos, hu]

private lemma second_increasing (hμ : 0 < μ) (hK : 1 ≤ K)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) b, HasDerivAt f (f' x) x)
    (hs : ∀ x ∈ Set.Icc (a : ℝ) b, ∀ y ∈ Set.Icc (a : ℝ) b,
      x < y → (f' y - f' x) / (y - x) ∈ Set.Icc μ (K * μ)) :
    ‖∑ n ∈ Icc a b, exponential (f n)‖ ≤
      8 * K * ((Icc a b).card * Real.sqrt μ + 1 / Real.sqrt μ) := by
  let δ := Real.sqrt μ
  have hδ : 0 < δ := Real.sqrt_pos.mpr hμ
  have he : δ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hK' : 0 < K := zero_lt_one.trans_le hK
  rcases le_or_gt 1 δ with hlarge | hsmall
  · apply (sum_le_count (Icc a b) f).trans
    refine (le_mul_of_one_le_right (by positivity) hlarge).trans ?_
    refine (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / δ)).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  rcases lt_or_ge b a with hab | hab
  · rw [Icc_eq_empty_of_lt hab, sum_empty, norm_zero]
    positivity
  have hd (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b)
      (y : ℝ) (hy : y ∈ Set.Icc (a : ℝ) b) (hxy : x ≤ y) :
      δ ^ 2 * (y - x) ≤ f' y - f' x ∧ f' y - f' x ≤ K * δ ^ 2 * (y - x) := by
    rcases hxy.eq_or_lt with rfl | hxy
    · simp
    obtain ⟨hl, hu⟩ := hs x hx y hy hxy
    rw [he]
    exact ⟨(le_div_iff₀ (sub_pos.mpr hxy)).mp hl, (div_le_iff₀ (sub_pos.mpr hxy)).mp hu⟩
  have hm : MonotoneOn f' (Set.Icc (a : ℝ) b) := by
    intro x hx y hy hxy
    exact sub_nonneg.mp ((mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hxy)).trans
      (hd x hx y hy hxy).1)
  let label (n : ℕ) := ⌊f' n + δ⌋
  let J := Icc (label a) (label b)
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  have ha := Set.left_mem_Icc.mpr hab'
  have hb := Set.right_mem_Icc.mpr hab'
  have hmap (n : ℕ) (hn : n ∈ Icc a b) : label n ∈ J := by
    have hx := real_mem hn
    exact mem_Icc.mpr ⟨Int.floor_mono (add_le_add_left (hm ha hx hx.1) δ),
      Int.floor_mono (add_le_add_left (hm hx hb hx.2) δ)⟩
  have hcount : (J.card : ℝ) ≤ K * δ ^ 2 * (Icc a b).card + 2 := by
    refine (strip_count (hm ha hb hab') δ).trans (add_le_add ?_ le_rfl)
    refine (hd _ ha _ hb hab').2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [real_card hab]
    linarith
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _k ∈ J, 4 / δ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      exact one_strip hδ hsmall.le hf hm (fun x hx y hy hxy => (hd x hx y hy hxy).1) k
    _ = (J.card : ℝ) * (4 / δ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcount (by positivity)).trans
      (strip_cost hδ hK (by positivity))

/-- Second derivative test with signed bounds on all secant slopes of the first
derivative. The sign is fixed on the interval and the derivative itself may vanish. -/
theorem vdc_second_of_slope (hμ : 0 < μ) (hK : 1 ≤ K)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) b, HasDerivAt f (f' x) x)
    (hs : (∀ x ∈ Set.Icc (a : ℝ) b, ∀ y ∈ Set.Icc (a : ℝ) b,
             x < y → (f' y - f' x) / (y - x) ∈ Set.Icc μ (K * μ)) ∨
          (∀ x ∈ Set.Icc (a : ℝ) b, ∀ y ∈ Set.Icc (a : ℝ) b,
             x < y → (f' y - f' x) / (y - x) ∈ Set.Icc (-(K * μ)) (-μ))) :
    ‖∑ n ∈ Icc a b, exponential (f n)‖ ≤
      8 * K * ((Icc a b).card * Real.sqrt μ + 1 / Real.sqrt μ) := by
  rcases hs with h | h
  · exact second_increasing hμ hK hf h
  rw [← norm_neg_phase]
  refine second_increasing (f := fun x => -f x) (f' := fun x => -f' x) hμ hK
    (fun x hx => (hf x hx).neg) ?_
  intro x hx y hy hxy
  obtain ⟨hl, hu⟩ := h x hx y hy hxy
  rw [show (-f' y - -f' x) / (y - x) = -((f' y - f' x) / (y - x)) by ring]
  constructor <;> linarith

/-- Second derivative test with pointwise second derivatives and an absolute constant 8. -/
theorem vdc_second (hμ : 0 < μ) (hK : 1 ≤ K)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (a : ℝ) b, HasDerivAt f' (f'' x) x)
    (hs : (∀ x ∈ Set.Icc (a : ℝ) b, f'' x ∈ Set.Icc μ (K * μ)) ∨
          (∀ x ∈ Set.Icc (a : ℝ) b, f'' x ∈ Set.Icc (-(K * μ)) (-μ))) :
    ‖∑ n ∈ Icc a b, exponential (f n)‖ ≤
      8 * K * ((Icc a b).card * Real.sqrt μ + 1 / Real.sqrt μ) := by
  have transfer {s : Set ℝ} (h : ∀ x ∈ Set.Icc (a : ℝ) b, f'' x ∈ s)
      (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) (y : ℝ) (hy : y ∈ Set.Icc (a : ℝ) b)
      (hxy : x < y) : (f' y - f' x) / (y - x) ∈ s := by
    have sub := Set.Icc_subset_Icc hx.1 hy.2
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f' f'' hxy
      (fun t ht => (hf' t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf' t (sub (Set.Ioo_subset_Icc_self ht)))
    rw [← he]
    exact h z (sub (Set.Ioo_subset_Icc_self hz))
  exact vdc_second_of_slope hμ hK hf (hs.imp transfer transfer)

end Chan.Cubic
