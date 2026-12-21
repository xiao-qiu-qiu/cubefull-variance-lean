import CubicLocalCurve
import CubicLocalWeight

/-! # Explicit dual frequencies and the weighted saddle sum on a row -/

noncomputable section
open Set Chan.Transition
namespace Chan.Cubic.LogDiff

def point (t h k : ℝ) := Real.sqrt (t*h/k+(h/2)^2) - h/2
def modes (N : ℕ) (a d t h : ℝ) :=
  (Finset.Icc 1 N).filter fun k : ℕ => point t h k ∈ Ioc a d
def bare (t h k : ℝ) :=
  let z := point t h k
  exponential (phase t h z + k*z + 1/8) / (Real.sqrt (k*fac h z) : ℂ)
def main (N : ℕ) (G ξ a b h t : ℝ) :=
  ∑ k ∈ modes N a (b-h) t h, (triangle G ξ h (point t h k):ℂ)*bare t h k

variable {P ξ L a b t u x : ℝ} {U h k n : ℕ}

lemma point_pos {h k : ℝ} (ht : 0 < t) (hh : 0 < h) (hk : 0 < k) :
    0 < point t h k := by
  rw [point, sub_pos, Real.lt_sqrt (by positivity)]
  linarith [show 0 < t*h/k by positivity]

lemma point_speed {h k : ℝ} (ht : 0 < t) (hh : 0 < h) (hk : 0 < k) :
    speed t h (point t h k) = k := by
  have hx := point_pos ht hh hk
  rw [speed, div_eq_iff (by positivity)]
  have he : point t h k * (point t h k + h) = t*h/k := by
    unfold point
    linarith only [Real.sq_sqrt (by positivity : 0 ≤ t*h/k+(h/2)^2)]
  rw [he, mul_div_cancel₀ _ hk.ne']

lemma point_eq {h k : ℝ} (_ht : 0 < t) (hh : 0 < h) (hk : 0 < k)
    (hx : 0 < x) (he : speed t h x = k) : point t h k = x := by
  rw [speed, div_eq_iff (by positivity)] at he
  have hh' : t*h/k = x*(x+h) := by rw [he]; field_simp
  rw [point, hh', show x*(x+h)+(h/2)^2 = (x+h/2)^2 by ring,
    Real.sqrt_sq (by positivity), add_sub_cancel_right]

lemma point_mono {h k v : ℝ} (hh : 0 < h) (hk : 0 < k) (ht : t ≤ v) :
    point t h k ≤ point v h k := by
  unfold point
  gcongr

private lemma lattice_eq {d : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) :
    (∑ i ∈ Finset.Ioc ⌊a⌋ ⌊d⌋, exponential (f i)) =
    ∑ i ∈ lattice a d, exponential (f i) := by
  have hi (i : ℤ) (h : i ∈ Finset.Ioc ⌊a⌋ ⌊d⌋) : (i.toNat:ℝ) = i := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg
      ((Int.floor_nonneg.mpr ha).trans (Finset.mem_Ioc.mp h).1.le)]
  refine Finset.sum_bij' (fun i _ => i.toNat) (fun j _ => (j:ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro i h
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp h
    exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt ha).mpr (by rw [hi i h]; exact Int.floor_lt.mp hl),
      Nat.le_floor (by rw [hi i h]; exact Int.le_floor.mp hr)⟩
  · intro i h
    obtain ⟨_,hl,hr⟩ := dp_lattice_bounds h
    exact Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr (by simpa using hl),
      Int.le_floor.mpr (by simpa using hr)⟩
  · exact fun i h => Int.toNat_of_nonneg ((Int.floor_nonneg.mpr ha).trans
      (Finset.mem_Ioc.mp h).1.le)
  · exact fun i _ => Int.toNat_natCast i
  exact fun i h => by rw [hi i h]

/-- The stationary transform at a fixed shape constant. -/
def Standard (K C : ℝ) : Prop :=
  ∀ (a b L lam : ℝ) (f p q : ℝ → ℝ), Curved a b L lam K f p q →
    ‖(∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, exponential (f n)) -
      ∑ k ∈ Finset.Ioc ⌊p a⌋ ⌊p b⌋, Osc.saddle a b f p q k‖ ≤
      C*(1+1/Real.sqrt lam)*(1+Real.log (2+|p a|+|p b|+lam+L))

lemma standard (K : ℝ) : ∃ C : ℝ, 0 < C ∧ Standard K C := by
  obtain ⟨C,hC,h⟩ := stationary_transform K
  refine ⟨C,hC,?_⟩
  intro a b L lam f p q hh
  simpa only [one_mul, Osc.saddle] using h a b L lam f p q hh 1 (Or.inl rfl)

namespace Box
variable (H : Box P U ξ L a b)
include H

private lemma to_dual (ht : times P U t) (hh : h ∈ rows P U L a b)
    (hu : u ∈ Icc a (b-h)) :
    (∑ j ∈ Finset.Ioc ⌊slope t h u⌋ ⌊slope t h (b-h)⌋,
        Osc.saddle u (b-h) (phase t h) (slope t h) (bend t h) j) =
      ∑ k ∈ (modes (cap P U) a (b-h) t h).filter (fun k : ℕ => u < point t h k),
        bare t h k := by
  let J := Finset.Ioc ⌊slope t h u⌋ ⌊slope t h (b-h)⌋
  let z (j : ℤ) := root u (b-h) (slope t h) j
  have hc := (H.curved ht hh).subinterval hu.1 hu.2 le_rfl
  have ht0 := H.tpos ht
  have hh0 : 0 < (h:ℝ) := by exact_mod_cast (row_mem hh).1
  have hu0 := H.apos.trans_le hu.1
  have hj (j : ℤ) (hj : j ∈ J) :
      ((-j).toNat:ℤ) = -j ∧ 1 ≤ (-j).toNat ∧
      speed t h (z j) = ((-j).toNat:ℝ) ∧ point t h (-j).toNat = z j := by
    obtain ⟨hm,he⟩ := root_spec hc hj
    have hx : 0 < z j := hu0.trans hm.1
    have hpos : 0 < speed t h (z j) := by unfold speed; positivity
    change -speed t h (z j) = (j:ℝ) at he
    have hneg : j < 0 := by exact_mod_cast (show (j:ℝ) < 0 by linarith)
    have hcast : ((-j).toNat:ℤ) = -j := by omega
    have he' : speed t h (z j) = ((-j).toNat:ℝ) := by
      rw [← Int.cast_natCast (-j).toNat, hcast, Int.cast_neg]
      linarith
    exact ⟨hcast, by omega, he', point_eq ht0 hh0 (he' ▸ hpos) hx he'⟩
  refine Finset.sum_bij (fun j _ => (-j).toNat) ?_ ?_ ?_ ?_
  · intro j hj'
    obtain ⟨_,h1,he,hp⟩ := hj j hj'
    have hx : z j ∈ Ioc u (b-h) := (root_spec hc hj').1
    have hx' : z j ∈ Ioc a (b-h) := ⟨hu.1.trans_lt hx.1,hx.2⟩
    have hle := (Nat.le_mul_of_pos_left (-j).toNat (row_mem hh).1).trans
      (H.cap_mul ht hh (Ioc_subset_Icc_self hx') he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1,hle⟩,
        by rw [hp]; exact hx'⟩, by rw [hp]; exact hx.1⟩
  · intro i hi j hj' he
    have hi' := (hj i hi).1
    have hj'' := (hj j hj').1
    omega
  · intro k hk
    obtain ⟨hm,hx⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1,hz⟩ := Finset.mem_filter.mp hm
    have hkp : (0:ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk1).1
    have he : slope t h (point t h k) = (-(k:ℤ):ℤ) := by
      rw [slope,point_speed ht0 hh0 hkp]
      push_cast
      rfl
    refine ⟨-(k:ℤ),Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr ?_, Int.le_floor.mpr ?_⟩,by simp⟩
    · rw [← he]
      exact hc.strict (left_mem_Icc.mpr hu.2) ⟨hx.le,hz.2⟩ hx
    rw [← he]
    exact hc.strict.monotoneOn ⟨hx.le,hz.2⟩ (right_mem_Icc.mpr hu.2) hz.2
  intro j hj'
  obtain ⟨hcast,_,he,hp⟩ := hj j hj'
  change exponential (phase t h (z j) - j*z j + 1/8) / (Real.sqrt (bend t h (z j)):ℂ) = _
  have hc' : ((-j).toNat:ℝ) = -(j:ℝ) := by rw [← Int.cast_natCast,hcast,Int.cast_neg]
  unfold bare
  dsimp only
  rw [hp,bend,he,hc',neg_mul _ (z j),sub_eq_add_neg]

lemma weighted_row (ht : times P U t) (hh : h ∈ rows P U L a b) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ u ∈ Icc a (b-h),
      ‖(∑ i ∈ Finset.Ioc ⌊u⌋ ⌊b-(h:ℝ)⌋, exponential (phase t h i)) -
       ∑ j ∈ Finset.Ioc ⌊slope t h u⌋ ⌊slope t h (b-h)⌋,
         Osc.saddle u (b-h) (phase t h) (slope t h) (bend t h) j‖ ≤ B) :
    ‖(∑ i ∈ lattice a (b-h), (triangle (smoothWidth U) ξ h i:ℂ) *
       exponential (phase t h i)) -
      main (cap P U) (smoothWidth U) ξ a b h t‖ ≤ B := by
  have hg := H.gpos
  have hξ := H.xpos
  have h0 : 0 ≤ (h:ℝ) := by positivity
  refine weighted (row_mem hh).2.1 hB (triangle (smoothWidth U) ξ h)
    (fun x hx _ _ hxy => triangle_mono hg.le hξ.le h0 (H.apos.trans_le hx.1) hxy)
    (fun _ hx => triangle_bounds hg.le hξ.le h0 (H.apos.trans_le hx.1))
    (lattice a (b-h)) (modes (cap P U) a (b-h) t h) (fun i => i) (fun k => point t h k)
    (fun i => exponential (phase t h i)) (fun k => bare t h k)
    (fun i hi => (dp_lattice_bounds hi).2) (fun _ hk => (Finset.mem_filter.mp hk).2) ?_
  intro u hu
  have hu0 := H.apos.trans_le hu.1
  have he : (lattice a (b-h)).filter (fun i : ℕ => u < (i:ℝ)) = lattice u (b-h) := by
    ext i
    simp only [lattice, Finset.mem_filter, Finset.mem_Ioc, ← Nat.floor_lt hu0.le]
    have ha := Nat.floor_mono hu.1
    omega
  have hu' := hs u hu
  rw [lattice_eq hu0.le, H.to_dual ht hh hu] at hu'
  rw [he]
  exact hu'

end Box
end Chan.Cubic.LogDiff
