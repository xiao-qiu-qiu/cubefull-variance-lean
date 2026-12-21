import CubicLocalSetup

/-! # Slope, curvature and frequency ranges for the logarithmic difference -/

noncomputable section
open Set Chan.Transition
namespace Chan.Cubic.LogDiff

def phase (t h x : ℝ) := t * Real.log (1 + h/x)
def speed (t h x : ℝ) := t*h/(x*(x+h))
def slope (t h x : ℝ) := -speed t h x
def fac (h x : ℝ) := 1/x + 1/(x+h)
def bend (t h x : ℝ) := speed t h x * fac h x
def curvature (P : ℝ) (U : ℕ) (L h : ℝ) := U*h/(P^4*L^3)

variable {P ξ L a b x y t : ℝ} {U h n : ℕ}

lemma phase_deriv {h : ℝ} (t : ℝ) (hh : 0 < h) (hx : 0 < x) :
    HasDerivAt (phase t h) (slope t h x) x := by
  have he := ((((hasDerivAt_id' x).inv hx.ne').const_mul h).const_add 1).log
    (by dsimp; positivity)
  unfold phase slope speed
  simp only [div_eq_mul_inv]
  convert he.const_mul t using 1
  simp only [Pi.inv_apply, ← div_eq_mul_inv]
  field_simp

lemma speed_deriv {h : ℝ} (t : ℝ) (hh : 0 < h) (hx : 0 < x) :
    HasDerivAt (speed t h) (-bend t h x) x := by
  have hd := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).add_const h)
  convert (hasDerivAt_const x (t*h)).div hd (by dsimp; positivity) using 1
  · rfl
  unfold bend speed fac
  simp only [Pi.mul_apply]
  field_simp
  ring

lemma bend_deriv {h : ℝ} (t : ℝ) (hh : 0 < h) (hx : 0 < x) :
    HasDerivAt (bend t h)
      (-(speed t h x * (fac h x^2 + (1/x)^2 + (1/(x+h))^2))) x := by
  have hd : HasDerivAt (fac h) (-(1/x)^2 - (1/(x+h))^2) x := by
    unfold fac
    simp only [one_div]
    convert ((hasDerivAt_id' x).inv hx.ne').add
      (((hasDerivAt_id' x).add_const h).inv (by positivity)) using 1
    simp only [inv_pow, div_eq_mul_inv, neg_mul, one_mul, sub_eq_add_neg]
  convert (speed_deriv t hh hx).mul hd using 1
  · rfl
  unfold bend
  ring

lemma fac_decr {h : ℝ} (hh : 0 < h) (hx : 0 < x) (hxy : x ≤ y) : fac h y ≤ fac h x :=
  add_le_add (one_div_le_one_div_of_le hx hxy)
    (one_div_le_one_div_of_le (by positivity) (by linarith))

namespace Box
variable (H : Box P U ξ L a b)
include H

lemma tpos (ht : times P U t) : 0 < t := (div_pos H.upos H.ppos).trans_le ht.1

lemma xlo (hx : x ∈ Icc a (b-h)) : L/P ≤ x := H.lo.trans hx.1
lemma xhi (hx : x ∈ Icc a (b-h)) : x+h ≤ P*L := (le_sub_iff_add_le.mp hx.2).trans H.hi

lemma fac_bounds (hx : x ∈ Icc a (b-h)) :
    1/(P*L) ≤ fac h x ∧ fac h x ≤ 2*P/L := by
  have hp := H.ppos
  have hl := H.lpos
  have hx0 := H.apos.trans_le hx.1
  unfold fac
  constructor
  · exact (one_div_le_one_div_of_le (by positivity) (H.xhi hx)).trans
      (le_add_of_nonneg_left (by positivity))
  have h1 := one_div_le_one_div_of_le (div_pos hl hp) (H.xlo hx)
  have h2 := one_div_le_one_div_of_le hx0 (show x ≤ x+h by simp)
  exact (add_le_add h1 (h2.trans h1)).trans_eq (by field_simp; ring)

lemma speeds (ht : times P U t) (hx : x ∈ Icc a (b-h)) :
    U*(h:ℝ)/(P^3*L^2) ≤ speed t h x ∧ speed t h x ≤ P^3*U*h/L^2 := by
  have hp := H.ppos
  have hl := H.lpos
  have hu := H.upos
  have hx0 := H.apos.trans_le hx.1
  have hx1 := H.xlo hx
  have hx2 := H.xhi hx
  have hx3 : x ≤ x+(h:ℝ) := by simp
  unfold speed
  constructor
  · calc
      _ = (U/P*h:ℝ)/(P*L*(P*L)) := by field_simp
      _ ≤ _ := div_le_div₀ (mul_nonneg (H.tpos ht).le (by positivity))
        (mul_le_mul_of_nonneg_right ht.1 (by positivity)) (by positivity)
        (mul_le_mul (hx3.trans hx2) hx2 (by positivity) (by positivity))
  calc
    _ ≤ P*U*h/(L/P*(L/P)) := div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right ht.2 (by positivity)) (by positivity)
      (mul_le_mul hx1 (hx1.trans hx3) (by positivity) hx0.le)
    _ = _ := by field_simp

lemma bends (ht : times P U t) (hx : x ∈ Icc a (b-h)) :
    curvature P U L h ≤ bend t h x ∧ bend t h x ≤ P^12*curvature P U L h := by
  have hp := H.ppos
  have hl := H.lpos
  have hs := H.speeds ht hx
  have hf := H.fac_bounds hx
  have hs0 : 0 ≤ speed t h x := (by positivity : 0 ≤ U*(h:ℝ)/(P^3*L^2)).trans hs.1
  constructor
  · exact le_trans (le_of_eq (by unfold curvature; field_simp))
      (mul_le_mul hs.1 hf.1 (by positivity) hs0)
  refine (mul_le_mul hs.2 hf.2 ((by positivity : 0 ≤ 1/(P*L)).trans hf.1)
    (by positivity)).trans ?_
  have he : 2*P^8 ≤ P^12 := by
    rw [show P^12 = P^4*P^8 by ring]
    exact mul_le_mul_of_nonneg_right (H.hp.trans (le_self_pow₀ H.p1 (by decide))) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he
    (show 0 ≤ curvature P U L h by unfold curvature; positivity))
  exact le_of_eq (by unfold curvature; field_simp)

lemma bend_lip (ht : times P U t) (hh : 1 ≤ h) (hx : x ∈ Icc a (b-h))
    (hy : y ∈ Icc a (b-h)) :
    |bend t h x - bend t h y| ≤ P^12*curvature P U L h/L*|x-y| := by
  have hp := H.ppos
  have hl := H.lpos
  have ht0 := H.tpos ht
  have hh0 : (0:ℝ) < h := by positivity
  let d (x : ℝ) := -(speed t h x * (fac h x^2 + (1/x)^2 + (1/(x+h))^2))
  have hd (u : ℝ) (hu : u ∈ Icc a (b-h)) : HasDerivAt (bend t h) (d u) u :=
    bend_deriv t hh0 (H.apos.trans_le hu.1)
  have hbound (u : ℝ) (hu : u ∈ Icc a (b-h)) :
      ‖d u‖ ≤ P^12*curvature P U L h/L := by
    have hu0 := H.apos.trans_le hu.1
    have hf := H.fac_bounds hu
    have hs := (H.speeds ht hu).2
    have hsf : 0 ≤ speed t h u := by unfold speed; positivity
    have hf0 : 0 ≤ fac h u := by unfold fac; positivity
    have hh' : fac h u^2 + (1/u)^2 + (1/(u+h))^2 ≤ 2*(2*P/L)^2 := by
      have hj := pow_le_pow_left₀ hf0 hf.2 2
      unfold fac at *
      nlinarith only [hj, show 0 ≤ 1/u * (1/(u+h)) by positivity]
    unfold d
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    refine (mul_le_mul hs hh' (by positivity) (by positivity)).trans ?_
    have he : 8*P^9 ≤ P^12 := by
      rw [show P^12 = P^3*P^9 by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by norm_num) H.hp 3])
        (by positivity)
    calc
      _ = 8*P^9*curvature P U L h/L := by unfold curvature; field_simp; ring
      _ ≤ _ := by unfold curvature; gcongr
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a (b-h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hd u hu).hasDerivWithinAt) hbound hy hx

lemma curved (ht : times P U t) (hh : h ∈ rows P U L a b) :
    Curved a (b-h) L (curvature P U L h) (P^12) (phase t h) (slope t h) (bend t h) := by
  obtain ⟨hh1,hab,_⟩ := row_mem hh
  have hh0 : (0:ℝ) < h := by positivity
  have hp := H.ppos
  have hl := H.lpos
  have hu := H.upos
  refine ⟨hab,H.hL,by unfold curvature; positivity,one_le_pow₀ H.p1,?_,?_,?_,?_,
    fun _ hx => (H.bends ht hx).1,fun _ hx => (H.bends ht hx).2,
    fun _ hx _ hy => H.bend_lip ht hh1 hx hy⟩
  · exact le_trans (b := P*L) (by linarith [H.hi,H.apos, Nat.cast_nonneg (α := ℝ) h])
      (mul_le_mul_of_nonneg_right (le_self_pow₀ H.p1 (by decide)) hl.le)
  · calc
      _ ≤ 1/P^4 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ H.p1 (by decide))
      _ = L^2*1 / (P^4*L^3)*L := by field_simp
      _ ≤ _ := by
        unfold curvature
        have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh1
        gcongr
        exact H.scale
  · exact fun _ hx => phase_deriv t hh0 (H.apos.trans_le hx.1)
  intro x hx
  simpa only [neg_neg] using! (speed_deriv t hh0 (H.apos.trans_le hx.1)).neg

lemma cap_mul (ht : times P U t) (hh : h ∈ rows P U L a b)
    (hx : x ∈ Icc a (b-h)) {k : ℕ} (hk : speed t h x = k) : h*k ≤ cap P U := by
  have hp := H.ppos
  have hl := H.lpos
  have hg := H.gpos
  have hh' := (row_mem hh).2.2
  apply Nat.le_floor
  rw [Nat.cast_mul, ← hk, ceilingM]
  calc
    _ ≤ h * (P^3*U*h/L^2) := mul_le_mul_of_nonneg_left (H.speeds ht hx).2 (by positivity)
    _ ≤ (P^2*L/smoothWidth U) * (P^3*U*(P^2*L/smoothWidth U)/L^2) := by gcongr
    _ = P^7 * (U/smoothWidth U^2) := by field_simp
    _ = _ := by
      congr 1
      exact (div_eq_iff (by positivity)).mpr (width_prod H.hu).symm

end Box
end Chan.Cubic.LogDiff
