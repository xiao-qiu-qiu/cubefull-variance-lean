import CubicCut
import CubicRecover
import CubicContDensity

/-!
# Dyadic boxes

The bottom interval is (1/2, 1]. Each integer occurs once and all
continuous subtractions use the same real endpoints as the discrete sum.
-/

noncomputable section
open MeasureTheory Finset
namespace Chan.Cubic

def width (i : ℕ) : ℝ := 2^i / 2

def blockSet (i : Base) : Finset Base := box (width i.1) (width i.2)

def grid (n : ℕ) : Finset Base := range (n+1) ×ˢ range (n+1)

lemma width_pos (i : ℕ) : 0 < width i := by unfold width; positivity

lemma width_min (i : ℕ) : 1/2 ≤ width i :=
  div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by norm_num)

lemma width_top (i : ℕ) : 2 * width i = ((2^i:ℕ):ℝ) := by
  unfold width
  push_cast
  ring

lemma width_succ (i : ℕ) : width (i+1) = ((2^i:ℕ):ℝ) := by
  unfold width
  push_cast
  rw [pow_succ,mul_div_cancel_right₀ _ (by norm_num)]

lemma layer_unique {i j : ℕ} {x : ℝ} (hi : x ∈ Set.Ioc (width i) (2*width i))
    (hj : x ∈ Set.Ioc (width j) (2*width j)) : i = j := by
  have h {m n : ℕ} (he : m < n) (hm : x ∈ Set.Ioc (width m) (2*width m))
      (hn : x ∈ Set.Ioc (width n) (2*width n)) : False := by
    have hmn : width (m+1) ≤ width n :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he) (by norm_num)
    rw [width_succ,← width_top] at hmn
    exact (not_le.mpr hn.1) (hm.2.trans hmn)
  exact le_antisymm (le_of_not_gt (fun he => h he hj hi)) (le_of_not_gt (fun he => h he hi hj))

lemma block_disjoint {i j : Base} (h : i ≠ j) : Disjoint (blockSet i) (blockSet j) := by
  refine Finset.disjoint_left.mpr fun l hi hj => ?_
  obtain ⟨hu,hu',hv,hv',_⟩ := mem_box.mp hi
  obtain ⟨hx,hx',hy,hy',_⟩ := mem_box.mp hj
  exact h (Prod.ext (layer_unique ⟨hu,hu'⟩ ⟨hx,hx'⟩) (layer_unique ⟨hv,hv'⟩ ⟨hy,hy'⟩))

lemma grouped_sum (s : Finset Base) (f : Base → ℝ) :
    (∑ i ∈ s.biUnion blockSet, f i) = ∑ j ∈ s, ∑ i ∈ blockSet j, f i :=
  Finset.sum_biUnion (fun _ _ _ _ hij => block_disjoint hij)

lemma grid_mem {n : ℕ} {i : Base} : i ∈ grid n ↔ i.1 ≤ n ∧ i.2 ≤ n := by
  simp only [grid,mem_product,mem_range,Nat.lt_succ_iff]

lemma covered {n m : ℕ} (hm : 1 ≤ m) (hn : m ≤ 2^n) :
    ∃ j ≤ n, (m:ℝ) ∈ Set.Ioc (width j) (2*width j) := by
  induction n with
  | zero =>
    rw [pow_zero] at hn
    rw [le_antisymm hn hm]
    exact ⟨0,le_rfl,by norm_num [width]⟩
  | succ n ih =>
    rcases le_or_gt m (2^n) with h|h
    · obtain ⟨j,hj,hmj⟩ := ih h
      exact ⟨j,hj.trans (Nat.le_succ _),hmj⟩
    · refine ⟨n+1,le_rfl,?_⟩
      rw [width_top,width_succ]
      exact ⟨Nat.cast_lt.mpr h,Nat.cast_le.mpr hn⟩

lemma grid_eq (n : ℕ) : (grid n).biUnion blockSet = bases (2^n) (2^n) := by
  ext i
  rw [mem_biUnion,mem_bases]
  constructor
  · rintro ⟨j,hj,hij⟩
    obtain ⟨h1,h2⟩ := grid_mem.mp hj
    obtain ⟨_,hb,_,hd,hg⟩ := mem_box.mp hij
    rw [width_top] at hb hd
    exact ⟨Nat.pos_of_ne_zero hg.1.ne_zero,(Nat.cast_le.mp hb).trans
      (Nat.pow_le_pow_right (by decide) h1),Nat.pos_of_ne_zero hg.2.1.ne_zero,
      (Nat.cast_le.mp hd).trans (Nat.pow_le_pow_right (by decide) h2),hg⟩
  · rintro ⟨hb,hb',hd,hd',hg⟩
    obtain ⟨j,hj,hj'⟩ := covered hb hb'
    obtain ⟨k,hk,hk'⟩ := covered hd hd'
    exact ⟨(j,k),grid_mem.mpr ⟨hj,hk⟩,mem_box.mpr ⟨hj'.1,hj'.2,hk'.1,hk'.2,hg⟩⟩

lemma discrete_split (n : ℕ) (f : ℕ → ℝ) :
    (∑ c ∈ Icc 1 (2^n), f c) = ∑ j ∈ range (n+1),
      ∑ c ∈ lattice (width j) (2*width j), f c := by
  induction n with
  | zero =>
    have hu : ⌊(1:ℝ)/2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    norm_num [width,lattice,hu]
  | succ n ih =>
    rw [sum_range_succ,← ih,width_top,width_succ,lattice,Nat.floor_natCast,Nat.floor_natCast]
    have he : Icc 1 ((2:ℕ)^(n+1)) = Icc 1 (2^n) ∪ Ioc (2^n) (2^(n+1)) := by
      ext m
      simp only [mem_Icc,mem_union,mem_Ioc,pow_succ]
      omega
    rw [he,sum_union]
    exact disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (mem_Icc.mp hx).2) (mem_Ioc.mp hy).1

lemma integral_split (H t c : ℝ) (n : ℕ) :
    (∫ v in Set.Ioc (1/2) (((2:ℕ)^n:ℕ):ℝ), diff H (period v c) t) =
      ∑ j ∈ range (n+1), ∫ v in Set.Ioc (width j) (2*width j), diff H (period v c) t := by
  induction n with
  | zero => norm_num [width]
  | succ n ih =>
    rw [sum_range_succ,← ih,width_top,width_succ]
    have h₁ : 1/2 ≤ (((2:ℕ)^n:ℕ):ℝ) := by
      have h : (1:ℝ) ≤ (((2:ℕ)^n:ℕ):ℝ) := by
        push_cast
        exact one_le_pow₀ (by norm_num)
      linarith
    have h₂ : (((2:ℕ)^n:ℕ):ℝ) ≤ (((2:ℕ)^(n+1):ℕ):ℝ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
    rw [← Set.Ioc_union_Ioc_eq_Ioc h₁ h₂]
    have hdis : Disjoint (Set.Ioc (1/2) (((2:ℕ)^n:ℕ):ℝ))
        (Set.Ioc (((2:ℕ)^n:ℕ):ℝ) (((2:ℕ)^(n+1):ℕ):ℝ)) :=
      Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy.1
    exact setIntegral_union hdis measurableSet_Ioc (diff_integrableOn_Ioc ..)
      (diff_integrableOn_Ioc ..)

theorem cut_split (H t : ℝ) (n : ℕ) :
    mainCut (2^n) H t = ∑ i ∈ grid n, residual H (width i.1) (width i.2) t := by
  unfold mainCut residual
  rw [sum_sub_distrib]
  congr 1
  · unfold part
    rw [← grid_eq,grouped_sum]
    rfl
  · rw [grid,sum_product,sum_comm]
    rw [discrete_split]
    apply sum_congr rfl
    intro j _
    simp only [localMean,lattice]
    rw [sum_comm (s := range (n+1))]
    apply sum_congr rfl
    intro c _
    rw [integral_split,Finset.mul_sum]

end Chan.Cubic
