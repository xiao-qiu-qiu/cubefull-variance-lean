import CubicLocalSetup

/-! # Transferring a uniform discrepancy bound on suffixes to an increasing weight -/

noncomputable section
open Set Chan.Transition
namespace Chan.Cubic.LogDiff

private lemma take_step (S : Finset ℕ) (x : ℕ → ℝ) (W : ℝ → ℝ) (g : ℕ → ℂ)
    {u v : ℝ} (d : ℝ) (huv : u < v) (hgap : ∀ i ∈ S, u < x i → v ≤ x i) :
    (∑ i ∈ S with u < x i, ((W (x i)-d:ℝ):ℂ) * g i) =
      ((W v-d:ℝ):ℂ) * (∑ i ∈ S with u < x i, g i) +
      ∑ i ∈ S with v < x i, ((W (x i)-W v:ℝ):ℂ) * g i := by
  rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hu : u < x i
  · rw [ite_eq_left hu, ite_eq_left hu]
    rcases (hgap i hi hu).eq_or_lt with he | he
    · simp [← he]
    rw [ite_eq_left he]
    push_cast
    ring
  simp [hu, mt (lt_trans huv) hu]

lemma weighted {a b B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    (W : ℝ → ℝ) (hw : MonotoneOn W (Icc a b))
    (hb : ∀ t ∈ Icc a b, W t ∈ Icc (0:ℝ) 1)
    (S T : Finset ℕ) (x y : ℕ → ℝ) (g j : ℕ → ℂ)
    (hx : ∀ i ∈ S, x i ∈ Ioc a b) (hy : ∀ i ∈ T, y i ∈ Ioc a b)
    (h : ∀ u ∈ Icc a b, ‖(∑ i ∈ S with u < x i, g i) -
      (∑ i ∈ T with u < y i, j i)‖ ≤ B) :
    ‖(∑ i ∈ S, (W (x i):ℂ)*g i) - (∑ i ∈ T, (W (y i):ℂ)*j i)‖ ≤ B := by
  have aux (s : Finset ℝ) (u d : ℝ) (hu : u ∈ Icc a b) (hd : d ≤ W u)
      (hs : ∀ t ∈ s, t ∈ Ioc u b)
      (h₁ : ∀ i ∈ S, u < x i → x i ∈ s) (h₂ : ∀ i ∈ T, u < y i → y i ∈ s) :
      ‖(∑ i ∈ S with u < x i, ((W (x i)-d:ℝ):ℂ)*g i) -
        (∑ i ∈ T with u < y i, ((W (y i)-d:ℝ):ℂ)*j i)‖ ≤ (1-d)*B := by
    induction s using Finset.strongInductionOn generalizing u d with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with he | he
      · subst s
        have hx' : S.filter (fun i => u < x i) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i hi hh => Finset.notMem_empty _ (h₁ i hi hh)
        have hy' : T.filter (fun i => u < y i) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i hi hh => Finset.notMem_empty _ (h₂ i hi hh)
        rw [hx', hy', Finset.sum_empty, Finset.sum_empty, sub_self, norm_zero]
        exact mul_nonneg (sub_nonneg.mpr (hd.trans (hb u hu).2)) hB
      let v := s.min' he
      have hv : v ∈ s := s.min'_mem he
      obtain ⟨huv,hvb⟩ := hs v hv
      have hv' : v ∈ Icc a b := ⟨hu.1.trans huv.le,hvb⟩
      have hgap (t : ℝ) (ht : t ∈ s) : v ≤ t := s.min'_le t ht
      have hh := ih (s.erase v) (Finset.erase_ssubset hv) v (W v) hv' le_rfl
        (fun t ht => by
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ht
          exact ⟨lt_of_le_of_ne (hgap t hm) (Ne.symm hne), (hs t hm).2⟩)
        (fun i hi hvi => Finset.mem_erase.mpr ⟨hvi.ne', h₁ i hi (huv.trans hvi)⟩)
        (fun i hi hvi => Finset.mem_erase.mpr ⟨hvi.ne', h₂ i hi (huv.trans hvi)⟩)
      rw [take_step S x W g d huv (fun i hi hi' => hgap _ (h₁ i hi hi')),
        take_step T y W j d huv (fun i hi hi' => hgap _ (h₂ i hi hi')),
        add_sub_add_comm, ← mul_sub]
      refine (norm_add_le ..).trans ((add_le_add ?_ hh).trans_eq
        (show (W v-d)*B + (1-W v)*B = (1-d)*B by ring))
      have hn := sub_nonneg.mpr (hd.trans (hw hu hv' huv.le))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (h u hu) hn
  have ha := left_mem_Icc.mpr hab
  have he := aux (S.image (fun i => x i) ∪ T.image (fun i => y i)) a 0 ha (hb a ha).1
    (by
      intro t ht
      rcases Finset.mem_union.mp ht with ht | ht
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
        exact hx i hi
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact hy i hi)
    (fun i hi _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
    (fun i hi _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  rw [Finset.filter_true_of_mem (fun i hi => (hx i hi).1),
    Finset.filter_true_of_mem (fun i hi => (hy i hi).1)] at he
  simpa only [sub_zero,one_mul] using he

end Chan.Cubic.LogDiff
