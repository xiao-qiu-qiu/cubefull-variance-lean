import CubicLocalPoint
import CubicRadical

/-! # Size and variation of a single pair of dual indices -/

noncomputable section
open Set Chan.Transition
namespace Chan.Cubic.LogDiff

def fourth (x : ℝ) := Real.sqrt (Real.sqrt x)
def unitSize (P : ℝ) (U : ℕ) (M : ℝ) := P^2 / fourth (U*M)
def amp (U : ℕ) (ξ L h k x : ℝ) :=
  triangle (smoothWidth U) ξ h x / (L * Real.sqrt (k * fac h x))

def weight (U : ℕ) (ξ L a b h k : ℝ) (n : ℕ) :=
  let x := point (ξ*n) h k
  if x ∈ Ioc a (b-h) then amp U ξ L h k x else 0

def pair (U : ℕ) (ξ θ L a b : ℝ) (h k n : ℕ) :=
  (weight U ξ L a b h k n : ℂ) * exponential (θ*h - h*(k:ℝ)/2 + 1/8)

variable {P ξ L a b M x y : ℝ} {U h k n : ℕ}

lemma fourth_pow (hx : 0 ≤ x) : fourth x ^ 4 = x := by
  rw [fourth, show 4 = 2*2 by rfl, pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hx]

lemma fourth_pos (hx : 0 < x) : 0 < fourth x := by unfold fourth; positivity

lemma unitSize_pos (hp : 0 < P) (hu : 1 ≤ U) (hm : 0 < M) : 0 < unitSize P U M := by
  unfold unitSize fourth
  positivity

/-- A single increasing run, with a possible jump down to zero at its right edge. -/
private def potential (a d A : ℝ) (w : ℝ → ℝ) (x : ℝ) :=
  if x ≤ a then 0 else if x ≤ d then w x else 2*A

private lemma potential_step {d A : ℝ} {w : ℝ → ℝ} (hA : 0 ≤ A)
    (hx : x ∈ Ioc a d → 0 ≤ w x ∧ w x ≤ A) (hy : y ∈ Ioc a d → 0 ≤ w y ∧ w y ≤ A)
    (hxy : x ≤ y) (hw : x ∈ Ioc a d → y ∈ Ioc a d → w x ≤ w y) :
    |(if y ∈ Ioc a d then w y else 0) - (if x ∈ Ioc a d then w x else 0)| ≤
      potential a d A w y - potential a d A w x := by
  have hx' : a < x → x ≤ d → 0 ≤ w x ∧ w x ≤ A := fun hu hv => hx ⟨hu,hv⟩
  have hy' : a < y → y ≤ d → 0 ≤ w y ∧ w y ≤ A := fun hu hv => hy ⟨hu,hv⟩
  have hw' : a < x → y ≤ d → w x ≤ w y :=
    fun hu hv => hw ⟨hu,hxy.trans hv⟩ ⟨hu.trans_le hxy,hv⟩
  simp only [potential,mem_Ioc,abs_le]
  split_ifs <;> grind

private lemma potential_bounds {d A : ℝ} {w : ℝ → ℝ} (hA : 0 ≤ A)
    (hx : x ∈ Ioc a d → 0 ≤ w x ∧ w x ≤ A) :
    0 ≤ potential a d A w x ∧ potential a d A w x ≤ 2*A := by
  simp only [potential,mem_Ioc] at *
  split_ifs <;> grind

namespace Box
variable (H : Box P U ξ L a b)
include H

lemma amp_mono (hh : 1 ≤ h) (hk : 1 ≤ k) (hx : 0 < x) (hxy : x ≤ y) :
    amp U ξ L h k x ≤ amp U ξ L h k y := by
  have hg := H.gpos
  have hl := H.lpos
  have hξ := H.xpos
  have hh0 : (0:ℝ) < h := by positivity
  have hk0 : (0:ℝ) < k := by positivity
  have hy := hx.trans_le hxy
  exact div_le_div₀ (triangle_bounds hg.le hξ.le hh0.le hy).1
    (triangle_mono hg.le hξ.le hh0.le hx hxy) (by unfold fac; positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (fac_decr hh0 hx hxy) hk0.le)) hl.le)

lemma amp_bound (hn : bandPlus U n) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hm : 0 < M) (hm' : M ≤ h*(k:ℝ)) (hx : point (ξ*n) h k ∈ Ioc a (b-h)) :
    0 ≤ amp U ξ L h k (point (ξ*n) h k) ∧
    amp U ξ L h k (point (ξ*n) h k) ≤ unitSize P U M := by
  let z := point (ξ*n) h k
  have ht := H.time hn
  have hh0 : (0:ℝ) < h := by positivity
  have hk0 : (0:ℝ) < k := by positivity
  have hp := H.ppos
  have hu := H.upos
  have hl := H.lpos
  have hz := H.apos.trans hx.1
  have hs : speed (ξ*n) h z = k := point_speed (H.tpos ht) hh0 hk0
  have hb := (H.speeds ht (Ioc_subset_Icc_self hx)).1
  rw [hs] at hb
  have ha : (U:ℝ)*M ≤ P^3*L^2*(k:ℝ)^2 := by
    rw [div_le_iff₀ (by positivity)] at hb
    exact (mul_le_mul_of_nonneg_left hm' hu.le).trans
      (by linarith only [mul_le_mul_of_nonneg_right hb hk0.le])
  have hfac : 1/(P*L) ≤ fac h z := (H.fac_bounds (Ioc_subset_Icc_self hx)).1
  have hf := (show 0 < 1/(P*L) by positivity).trans_le hfac
  have hc := fourth_pos (mul_pos hu hm)
  have htri := triangle_bounds H.gpos.le H.xpos.le hh0.le hz
  change 0 ≤ triangle _ _ _ _ / (L * Real.sqrt (k * fac h z)) ∧
    triangle _ _ _ _ / (L * Real.sqrt (k * fac h z)) ≤ _
  refine ⟨div_nonneg htri.1 (by positivity), ?_⟩
  refine (div_le_div_of_nonneg_right htri.2 (by positivity :
    0 ≤ L * Real.sqrt (k * fac h z))).trans ?_
  unfold unitSize
  rw [div_le_div_iff₀ (by positivity) hc,one_mul]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [fourth_pow (by positivity),mul_pow,mul_pow,
    show (Real.sqrt (k*fac h z))^4 = (k*fac h z)^2 by
      rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity)]]
  calc
    _ ≤ P^3*L^2*(k:ℝ)^2 := ha
    _ ≤ P^6*L^2*(k:ℝ)^2 := by
      gcongr
      · exact H.p1
      norm_num
    _ = (P^2)^4 * (L^4 * (k*(1/(P*L)))^2) := by field_simp
    _ ≤ _ := by gcongr

lemma pair_size (θ : ℝ) (hn : bandPlus U n) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hm : 0 < M) (hm' : M ≤ h*(k:ℝ)) :
    ‖pair U ξ θ L a b h k n‖ ≤ unitSize P U M := by
  rw [pair,norm_mul,exp_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  simp only [weight]
  split
  next hx =>
    obtain ⟨hl,hr⟩ := H.amp_bound hn hh hk hm hm' hx
    rwa [abs_of_nonneg hl]
  rw [abs_zero]
  exact (unitSize_pos H.ppos H.hu hm).le

lemma pair_change (θ : ℝ) (hh : 1 ≤ h) (hk : 1 ≤ k) (hm : 0 < M) (hm' : M ≤ h*(k:ℝ)) :
    ∑ n ∈ wideBand U, ‖pair U ξ θ L a b h k (n+1) - pair U ξ θ L a b h k n‖ ≤
      2*unitSize P U M := by
  let X (n : ℕ) := point (ξ*n) h k
  let A := unitSize P U M
  let w := amp U ξ L h k
  let V (n : ℕ) := potential a (b-h) A w (X n)
  have ha := (unitSize_pos H.ppos H.hu hm).le
  have hb (n : ℕ) (hn : bandPlus U n) (hx : X n ∈ Ioc a (b-h)) :
      0 ≤ w (X n) ∧ w (X n) ≤ A := H.amp_bound hn hh hk hm hm' hx
  have he (n : ℕ) (hn : n ∈ wideBand U) :
      ‖pair U ξ θ L a b h k (n+1) - pair U ξ θ L a b h k n‖ ≤ V (n+1)-V n := by
    rw [pair,pair,← sub_mul,norm_mul,exp_norm,mul_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    obtain ⟨hn1,hn2⟩ := band_mem H.hu hn
    have hxy : X n ≤ X (n+1) :=
      point_mono (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (by push_cast; linarith) H.xpos.le)
    exact potential_step ha (hb _ hn1) (hb _ hn2) hxy
      (fun hx _ => H.amp_mono hh hk (H.apos.trans hx.1) hxy)
  refine (Finset.sum_le_sum he).trans ?_
  let l := ⌈(U:ℝ)/2⌉₊
  have hle : l ≤ 3*U := Nat.ceil_le.mpr (by push_cast; linarith [H.upos])
  have hset : wideBand U = Finset.Ico l (3*U+1) := by
    ext
    change _ ∈ Finset.Icc l (3*U) ↔ _
    rw [Finset.mem_Icc,Finset.mem_Ico]
    omega
  have hv1 := (band_mem H.hu (n := l) (Finset.mem_Icc.mpr ⟨le_rfl,hle⟩)).1
  have hv2 := (band_mem H.hu (n := 3*U) (Finset.mem_Icc.mpr ⟨hle,le_rfl⟩)).2
  rw [hset, Finset.sum_Ico_sub V (by omega)]
  exact (sub_le_self _ (potential_bounds ha (hb _ hv1)).1).trans (potential_bounds ha (hb _ hv2)).2

end Box
end Chan.Cubic.LogDiff
