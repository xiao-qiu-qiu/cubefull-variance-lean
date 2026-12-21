import CubicFirst

/-! # Secant bounds, unique saddles, and the quadratic coordinate on a ray -/

noncomputable section
open Set Chan.Transition
namespace Chan.Cubic

variable {a b x y L lam K : ℝ} {f p q : ℝ → ℝ}

lemma Osc.secant {u v : ℝ} (hxy : x ≤ y)
    (hp : ∀ t ∈ Icc x y, HasDerivAt p (q t) t)
    (hb : ∀ t ∈ Icc x y, u ≤ q t ∧ q t ≤ v) :
    u * (y-x) ≤ p y - p x ∧ p y - p x ≤ v * (y-x) := by
  have hm : MonotoneOn (fun t => p t - u*t) (Icc x y) := by
    apply slope_mono (q := fun t => q t-u)
    · intro t ht
      simpa using! (hp t ht).sub ((hasDerivAt_id' t).const_mul u)
    exact fun t ht => sub_nonneg.mpr (hb t ht).1
  have hn : MonotoneOn (fun t => v*t - p t) (Icc x y) := by
    apply slope_mono (q := fun t => v-q t)
    · intro t ht
      simpa using! ((hasDerivAt_id' t).const_mul v).sub (hp t ht)
    exact fun t ht => sub_nonneg.mpr (hb t ht).2
  have hx := left_mem_Icc.mpr hxy
  have hy := right_mem_Icc.mpr hxy
  constructor <;> linarith only [hm hx hy hxy, hn hx hy hxy]

lemma Curved.secant (h : Curved a b L lam K f p q) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x ≤ y) : lam * (y-x) ≤ p y-p x ∧ p y-p x ≤ K*lam*(y-x) := by
  have hi := Icc_subset_Icc hx.1 hy.2
  exact Osc.secant hxy (fun t ht => h.deriv2 t (hi ht))
    fun t ht => ⟨h.lower t (hi ht), h.upper t (hi ht)⟩

lemma Curved.strict (h : Curved a b L lam K f p q) : StrictMonoOn p (Icc a b) := by
  intro x hx y hy hxy
  exact sub_pos.mp ((mul_pos h.hlam (sub_pos.mpr hxy)).trans_le (h.secant hx hy hxy.le).1)

lemma root_spec (h : Curved a b L lam K f p q) {k : ℤ} (hk : k ∈ Finset.Ioc ⌊p a⌋ ⌊p b⌋) :
    root a b p k ∈ Ioc a b ∧ p (root a b p k) = k := by
  obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hk
  have h1 := Int.floor_lt.mp ha
  have h2 := Int.le_floor.mp hb
  have hc : ContinuousOn p (Icc a b) :=
    fun t ht => (h.deriv2 t ht).continuousAt.continuousWithinAt
  have he : ∃ z ∈ Icc a b, p z = k := intermediate_value_Icc h.hab hc ⟨h1.le,h2⟩
  obtain ⟨hm,hs⟩ := Function.invFunOn_pos he
  refine ⟨⟨lt_of_le_of_ne hm.1 ?_, hm.2⟩,hs⟩
  intro heq
  exact h1.ne ((congrArg p heq).trans hs)

lemma root_unique (h : Curved a b L lam K f p q) {k : ℤ} (hk : k ∈ Finset.Ioc ⌊p a⌋ ⌊p b⌋)
    (hx : x ∈ Icc a b) (he : p x = k) : x = root a b p k := by
  obtain ⟨hz,hz'⟩ := root_spec h hk
  exact h.strict.injOn hx (Ioc_subset_Icc_self hz) (he.trans hz'.symm)

namespace Osc

def width (lam : ℝ) := 1 / Real.sqrt lam

lemma width_pos (hl : 0 < lam) : 0 < width lam := by unfold width; positivity

lemma width_sq (hl : 0 < lam) : lam * width lam ^ 2 = 1 := by
  rw [width, div_pow, one_pow, Real.sq_sqrt hl.le, mul_one_div, div_self hl.ne']

lemma inv_width (hl : 0 < lam) : 1 / (lam * width lam) = width lam := by
  rw [div_eq_iff (mul_pos hl (width_pos hl)).ne']
  linarith only [width_sq hl]

structure Ray (b L lam K : ℝ) (f p q : ℝ → ℝ) : Prop extends Curved 0 b L lam K f p q where
  f0 : f 0 = 0
  p0 : p 0 = 0

def radial (f : ℝ → ℝ) (c x : ℝ) : ℝ := Real.sqrt (2*c*f x)
def coord (f : ℝ → ℝ) (c x : ℝ) : ℝ := radial f c x / c

namespace Ray

variable (h : Ray b L lam K f p q)
include h

lemma c_bounds : lam ≤ q 0 ∧ q 0 ≤ K*lam :=
  ⟨h.lower 0 (left_mem_Icc.mpr h.hab), h.upper 0 (left_mem_Icc.mpr h.hab)⟩

lemma c_pos : 0 < q 0 := h.hlam.trans_le h.c_bounds.1

private lemma sandwich {u v : ℝ} (hx : x ∈ Icc 0 b) (hu : 0 ≤ u)
    (hb : ∀ t ∈ Icc 0 x, u ≤ q t ∧ q t ≤ v) :
    u*x ≤ p x ∧ p x ≤ v*x ∧ u*x^2 ≤ 2*f x ∧ 2*f x ≤ v*x^2 ∧
    u*x ≤ radial f (q 0) x ∧ radial f (q 0) x ≤ v*x := by
  have hi : Icc 0 x ⊆ Icc 0 b := Icc_subset_Icc le_rfl hx.2
  have hs (t : ℝ) (ht : t ∈ Icc 0 x) : u*t ≤ p t ∧ p t ≤ v*t := by
    have ht' : Icc 0 t ⊆ Icc 0 x := Icc_subset_Icc le_rfl ht.2
    simpa only [h.p0, sub_zero] using secant ht.1
      (fun z hz => h.deriv2 z (hi (ht' hz))) (fun z hz => hb z (ht' hz))
  have hd (c t : ℝ) : HasDerivAt (fun z : ℝ => c*z^2/2) (c*t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul c).div_const 2 using 1
    simp
    ring
  have hm : MonotoneOn (fun t => f t - u*t^2/2) (Icc 0 x) :=
    slope_mono (q := fun t => p t - u*t)
      (fun t ht => (h.deriv t (hi ht)).sub (hd u t)) (fun t ht => sub_nonneg.mpr (hs t ht).1)
  have hn : MonotoneOn (fun t => v*t^2/2 - f t) (Icc 0 x) :=
    slope_mono (q := fun t => v*t - p t)
      (fun t ht => (hd v t).sub (h.deriv t (hi ht))) (fun t ht => sub_nonneg.mpr (hs t ht).2)
  have h0 := left_mem_Icc.mpr hx.1
  have ht := right_mem_Icc.mpr hx.1
  have hl : u*x^2 ≤ 2*f x := by linarith only [hm h0 ht hx.1, h.f0]
  have hr : 2*f x ≤ v*x^2 := by linarith only [hn h0 ht hx.1, h.f0]
  have hc := hb 0 h0
  have hq := h.c_pos
  have hf := (mul_nonneg hu (sq_nonneg x)).trans hl
  have hv := hu.trans (hc.1.trans hc.2)
  have hx0 := hx.1
  refine ⟨(hs x ht).1,(hs x ht).2,hl,hr,?_,?_⟩
  · apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_le_mul hc.1 hl (by positivity) hq.le]
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith only [mul_le_mul hc.2 hr hf hv]⟩

lemma bounds (hx : x ∈ Icc 0 b) :
    lam*x ≤ p x ∧ p x ≤ K*lam*x ∧ lam*x^2 ≤ 2*f x ∧ 2*f x ≤ K*lam*x^2 ∧
    lam*x ≤ radial f (q 0) x ∧ radial f (q 0) x ≤ K*lam*x :=
  h.sandwich hx h.hlam.le (fun t ht =>
    ⟨h.lower t ⟨ht.1,ht.2.trans hx.2⟩, h.upper t ⟨ht.1,ht.2.trans hx.2⟩⟩)

lemma taylor (hx : x ∈ Icc 0 b) :
    |q x-q 0| ≤ K*lam/L*x ∧ |f x - q 0*x^2/2| ≤ K*lam/L*x^3 ∧
    |radial f (q 0) x - q 0*x| ≤ K*lam/L*x^2 ∧
    |p x - radial f (q 0) x| ≤ 2*(K*lam/L)*x^2 := by
  let A := K*lam/L
  have hA : 0 ≤ A := by
    have := h.hlam
    have hk := h.hK
    have hl := h.hL
    unfold A
    positivity
  have hq (t : ℝ) (ht : t ∈ Icc 0 x) : |q t-q 0| ≤ A*x := by
    have hh := h.lip t ⟨ht.1,ht.2.trans hx.2⟩ 0 (left_mem_Icc.mpr h.hab)
    rw [sub_zero, abs_of_nonneg ht.1] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left ht.2 hA)
  have hb := h.sandwich (u := max 0 (q 0 - A*x)) (v := q 0 + A*x) hx (le_max_left ..)
    (fun t ht => by
      have hh := abs_le.mp (hq t ht)
      exact ⟨max_le (h.hlam.le.trans (h.lower t ⟨ht.1,ht.2.trans hx.2⟩))
        (by linarith), by linarith⟩)
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hb
  have hp := (mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (q 0 - A*x)) hx.1)
  have hf := (mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (q 0 - A*x)) (sq_nonneg x))
  have hn := mul_nonneg hA (pow_nonneg hx.1 3)
  refine ⟨hq x (right_mem_Icc.mpr hx.1),?_,?_,?_⟩
  · rw [abs_le]
    change -(A*x^3) ≤ _ ∧ _ ≤ A*x^3
    constructor <;> linarith only [hf,h3,h4,hn]
  · rw [abs_le]
    change -(A*x^2) ≤ _ ∧ _ ≤ A*x^2
    constructor <;> linarith only [hp,h5,h6]
  rw [abs_le]
  change -(2*A*x^2) ≤ _ ∧ _ ≤ 2*A*x^2
  constructor <;> linarith only [hp,h1,h2,h5,h6]

end Ray
end Osc
end Chan.Cubic
