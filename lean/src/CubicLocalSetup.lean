import CubicStationary
import CubicLocalAvg
import CubicProduct

/-! # Active rows and uniform scales for the short logarithmic difference -/

noncomputable section
open Set Chan.Transition
namespace Chan.Cubic.LogDiff

structure Box (P : ℝ) (U : ℕ) (ξ L a b : ℝ) : Prop where
  hp : 2 ≤ P
  hu : 1 ≤ U
  hL : 1 ≤ L
  scale : L^2 ≤ U
  lo : L/P ≤ a
  hi : b ≤ P*L
  hab : a ≤ b
  lower : 2/P ≤ ξ
  upper : 4*ξ ≤ P

def rows (P : ℝ) (U : ℕ) (L a b : ℝ) :=
  Finset.Icc 1 ⌊min (b-a) (P^2*L / smoothWidth U)⌋₊

def ceilingM (P : ℝ) (U : ℕ) : ℝ := P^7 * (U:ℝ)^((5:ℝ)/11)
def cap (P : ℝ) (U : ℕ) := ⌊ceilingM P U⌋₊

def bandPlus (U n : ℕ) := (U:ℝ)/2 ≤ n ∧ (n:ℝ) ≤ 4*U
def times (P : ℝ) (U : ℕ) (t : ℝ) := (U:ℝ)/P ≤ t ∧ t ≤ P*U

variable {P ξ L a b x t : ℝ} {U h n : ℕ}

lemma band_mem (hu : 1 ≤ U) (hn : n ∈ wideBand U) : bandPlus U n ∧ bandPlus U (n+1) := by
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hn
  have hh := Nat.ceil_le.mp hl
  have he : (n:ℝ) ≤ 3*U := by exact_mod_cast hr
  have hu' : 1 ≤ (U:ℝ) := by exact_mod_cast hu
  unfold bandPlus
  push_cast
  exact ⟨⟨hh,by linarith⟩,by constructor <;> linarith⟩

lemma wide_card (hu : 1 ≤ U) : ((wideBand U).card:ℝ) ≤ 4*U := by
  unfold wideBand
  rw [Nat.card_Icc]
  exact_mod_cast (show 3*U+1-⌈(U:ℝ)/2⌉₊ ≤ 4*U by omega)

lemma width_one (hu : 1 ≤ U) : 1 ≤ smoothWidth U :=
  Real.one_le_rpow (by exact_mod_cast hu) (by norm_num)

lemma width_prod (hu : 1 ≤ U) :
    (U:ℝ)^((5:ℝ)/11)*smoothWidth U^2 = U := by
  have hu0 : (0:ℝ) < U := by positivity
  unfold smoothWidth
  rw [← Real.rpow_mul_natCast hu0.le, ← Real.rpow_add hu0]
  norm_num

lemma width_five (hu : 1 ≤ U) : (U:ℝ) ≤ smoothWidth U^5 := by
  unfold smoothWidth
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg U)]
  exact Real.self_le_rpow_of_one_le (by exact_mod_cast hu) (by norm_num)

lemma ceiling_le (hp : 2 ≤ P) (hu : 1 ≤ U) :
    1 ≤ ceilingM P U ∧ ceilingM P U ≤ P^7 * U := by
  unfold ceilingM
  have hu' : (1:ℝ) ≤ U := by exact_mod_cast hu
  exact ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (Real.one_le_rpow hu' (by norm_num)), mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le hu' (by norm_num)) (by positivity)⟩

lemma row_mem (hh : h ∈ rows P U L a b) :
    1 ≤ h ∧ a ≤ b - h ∧ (h:ℝ) ≤ P^2*L/smoothWidth U := by
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hh
  obtain ⟨h1,h2⟩ := le_min_iff.mp ((Nat.le_floor_iff' (by omega : h ≠ 0)).mp hr)
  exact ⟨hl,by linarith,h2⟩

lemma triangle_bounds {G h : ℝ} (hg : 0 ≤ G) (hξ : 0 ≤ ξ) (hh : 0 ≤ h) (hx : 0 < x) :
    0 ≤ triangle G ξ h x ∧ triangle G ξ h x ≤ 1 := by
  have hl := Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hh hx.le))
  exact ⟨le_max_left .., max_le zero_le_one (sub_le_self _ (by positivity))⟩

lemma triangle_mono {G h y : ℝ} (hg : 0 ≤ G) (hξ : 0 ≤ ξ) (hh : 0 ≤ h)
    (hx : 0 < x) (hxy : x ≤ y) : triangle G ξ h x ≤ triangle G ξ h y := by
  have hy := hx.trans_le hxy
  unfold triangle
  exact max_le_max le_rfl (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (add_le_add le_rfl (div_le_div_of_nonneg_left hh hx hxy))) (by positivity)) _)

namespace Box
variable (H : Box P U ξ L a b)
include H

lemma p1 : 1 ≤ P := by linarith [H.hp]
lemma ppos : 0 < P := zero_lt_one.trans_le H.p1
lemma upos : (0:ℝ) < U := by exact_mod_cast H.hu
lemma u1 : (1:ℝ) ≤ U := by exact_mod_cast H.hu
lemma lpos : 0 < L := zero_lt_one.trans_le H.hL
lemma apos : 0 < a := (div_pos H.lpos H.ppos).trans_le H.lo
lemma xpos : 0 < ξ := (div_pos (by norm_num) H.ppos).trans_le H.lower
lemma gl : 1 ≤ smoothWidth U := width_one H.hu
lemma gpos : 0 < smoothWidth U := zero_lt_one.trans_le H.gl
lemma lu : L ≤ U := le_trans (le_self_pow₀ H.hL (by decide : (2:ℕ) ≠ 0)) H.scale

lemma time (hn : bandPlus U n) : times P U (ξ*n) := by
  have hp := H.ppos
  have hu := H.upos
  constructor
  · calc
      _ = 2/P*((U:ℝ)/2) := by ring
      _ ≤ _ := mul_le_mul H.lower hn.1 (by positivity) H.xpos.le
  calc
    _ ≤ ξ*(4*(U:ℝ)) := mul_le_mul_of_nonneg_left hn.2 H.xpos.le
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right H.upper hu.le]

lemma rows_sub : rows P U L a b ⊆ Finset.Icc 1 ⌊b⌋₊ := by
  intro h hh
  obtain ⟨h1,h2,_⟩ := row_mem hh
  exact Finset.mem_Icc.mpr ⟨h1,Nat.le_floor (by linarith [H.apos])⟩

lemma row_of_nonzero (hn : n ∈ lattice a (b-h)) (hh : 1 ≤ h)
    (hw : triangle (smoothWidth U) ξ h n ≠ 0) : h ∈ rows P U L a b := by
  obtain ⟨hn0,hna,hnb⟩ := dp_lattice_bounds hn
  have hx : (0:ℝ) < n := by positivity
  have hh0 : (0:ℝ) < h := by positivity
  have hg := H.gpos
  have hp := H.ppos
  have hξ := H.xpos
  have hl := H.lpos
  have hlog : (h:ℝ)/(n+h) ≤ Real.log (1+(h:ℝ)/n) := by
    have h1 : (0:ℝ) < 1+(h:ℝ)/n := by positivity
    have he := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
    rw [Real.log_inv] at he
    have hid : (1+(h:ℝ)/n)⁻¹ - 1 = -(h/(n+h:ℝ)) := by field_simp; ring
    rw [hid] at he
    linarith
  have hcut : 4*smoothWidth U*ξ*Real.log (1+(h:ℝ)/n) < 1 := by
    by_contra! ht
    exact hw (max_eq_left (sub_nonpos.mpr ht))
  have ht := (mul_le_mul_of_nonneg_left hlog (by positivity :
    0 ≤ 4*smoothWidth U*ξ)).trans hcut.le
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at ht
  have hj : 1 ≤ 4*ξ*P := by linarith [(div_le_iff₀ hp).mp H.lower]
  refine Finset.mem_Icc.mpr ⟨hh, Nat.le_floor (le_min (by linarith) ?_)⟩
  rw [le_div_iff₀ hg]
  calc
    _ ≤ h*smoothWidth U*(4*ξ*P) := le_mul_of_one_le_right (by positivity) hj
    _ = 4*smoothWidth U*ξ*h*P := by ring
    _ ≤ (n+h:ℝ)*P := mul_le_mul_of_nonneg_right (by linarith) hp.le
    _ ≤ _ := by
      have he : (n+h:ℝ) ≤ P*L := by linarith [H.hi]
      linarith only [mul_le_mul_of_nonneg_right he hp.le]

lemma local_rows (θ : ℝ) (n : ℕ) :
    localError U ξ θ L a b n =
      ∑ h ∈ rows P U L a b, exponential (θ*h) * shortRow (smoothWidth U) ξ a b h n / (L:ℂ) := by
  rw [localError, ← Finset.sum_div]
  congr 1
  symm
  apply Finset.sum_subset H.rows_sub
  intro h hh he
  suffices shortRow (smoothWidth U) ξ a b h n = 0 by rw [this, mul_zero]
  apply Finset.sum_eq_zero
  intro j hj
  have hw : triangle (smoothWidth U) ξ h j = 0 :=
    Classical.byContradiction fun hw => he (H.row_of_nonzero hj (Finset.mem_Icc.mp hh).1 hw)
  rw [hw, Complex.ofReal_zero, zero_mul]

end Box
end Chan.Cubic.LogDiff
