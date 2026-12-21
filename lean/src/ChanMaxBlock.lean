import ChanMaxCov
import Mathlib.MeasureTheory.Integral.Prod

/-!
# From additive shifts to multiplicative shifts

We insert an intermediate point in a fixed-length interval just beyond
the moving right endpoint. The intermediate increments can then be
integrated on a rectangle with a fixed range of additive shifts.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open MeasureTheory Finset
namespace Chan.Maximal

def mass (s : Finset ℕ) : ℝ :=
  ∑ n ∈ s, ∑ m ∈ s, (Nat.gcd n m : ℝ)

theorem mass_nonneg (s : Finset ℕ) : 0 ≤ mass s :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _

def inc (s : Finset ℕ) (x y : ℝ) : ℝ :=
  ∑ n ∈ s, (saw (y*n) - saw (x*n))

theorem inc_diff (s : Finset ℕ) (x y z : ℝ) : inc s x z - inc s y z = inc s x y := by
  unfold inc
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem inc_bound (s : Finset ℕ) (x y : ℝ) : |inc s x y| ≤ s.card := by
  unfold inc
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (s := s) (g := fun _ => (1:ℝ)) fun _ _ => saw_diff_le _ _).trans_eq (by simp)

theorem inc_measurable {α : Type} [MeasurableSpace α] (s : Finset ℕ)
    {x y : α → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun v => inc s (x v) (y v)) := by
  unfold inc
  exact Finset.measurable_fun_sum s fun n _ =>
    (measurable_saw.comp (hy.mul_const (n : ℝ))).sub (measurable_saw.comp (hx.mul_const (n : ℝ)))

theorem inc_sq_integrable {α : Type} [MeasurableSpace α] (s : Finset ℕ)
    {μ : Measure α} [IsFiniteMeasure μ] {x y : α → ℝ}
    (hx : Measurable x) (hy : Measurable y) :
    Integrable (fun v => (inc s (x v) (y v))^2) μ := by
  refine Integrable.of_bound ((inc_measurable s hx hy).pow_const 2).aestronglyMeasurable
    ((s.card : ℝ)^2) (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (inc_bound _ _ _) _

def kernel (s : Finset ℕ) (t x : ℝ) : ℝ := (inc s x (x+t))^2

theorem kernel_nonneg (s : Finset ℕ) (t x : ℝ) : 0 ≤ kernel s t x := sq_nonneg _

theorem kernel_int (s : Finset ℕ) (t a b : ℝ) :
    IntegrableOn (kernel s t) (Set.Ioc a b) :=
  inc_sq_integrable s measurable_id (measurable_id.add_const t)

theorem kernel_period (s : Finset ℕ) (t : ℝ) : Function.Periodic (kernel s t) 1 := by
  intro x
  change (∑ n ∈ s, jump n t (x+1))^2 = (∑ n ∈ s, jump n t x)^2
  simp only [jump_period]

theorem kernel_unit (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Set.Ioc (0:ℝ) 1, kernel s t x) ≤ 2*t*mass s := by
  have hsum (x : ℝ) : kernel s t x = ∑ n ∈ s, ∑ m ∈ s, jump n t x * jump m t x := by
    change (∑ n ∈ s, jump n t x)^2 = _
    rw [sq, sum_mul]
    simp only [mul_sum]
  simp_rw [hsum]
  rw [integral_finsetSum s (fun n _ => integrable_finsetSum s
    (fun m _ => jump_prod_integrable n m t))]
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [integral_finsetSum s (fun m _ => jump_prod_integrable n m t), mul_sum]
  exact sum_le_sum fun m _ => covariance (hs n hn) m ht

theorem kernel_long (s : Finset ℕ) (t : ℝ) :
    (∫ x in Set.Ioc (0:ℝ) 2048, kernel s t x) =
      2048 * ∫ x in Set.Ioc (0:ℝ) 1, kernel s t x := by
  have hi (a b : ℝ) : IntervalIntegrable (kernel s t) volume a b :=
    intervalIntegrable_iff.mpr (kernel_int s t (min a b) (max a b))
  have h := (kernel_period s t).intervalIntegral_add_zsmul_eq (2048 : ℤ) 0 hi
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2048),
      ← intervalIntegral.integral_of_le zero_le_one]
  norm_num [zsmul_eq_mul] at h
  exact h

abbrev domain : Set ℝ := Set.Ioc (1/1024 : ℝ) 1024

theorem kernel_rescale (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    {q t : ℝ} (hq : 1 ≤ q) (hq' : q ≤ 2) (ht : 0 ≤ t) :
    (∫ x in domain, kernel s t (q*x)) ≤ 4096*t*mass s := by
  have hqp : 0 < q := by linarith
  have hab : (1/1024 : ℝ) ≤ 1024 := by norm_num
  have hsubset : Set.Ioc (q*(1/1024)) (q*1024) ⊆ Set.Ioc (0:ℝ) 2048 := by
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    exact ⟨by linarith, by linarith⟩
  calc
    _ ≤ q * ∫ x in domain, kernel s t (q*x) :=
      le_mul_of_one_le_left (integral_nonneg fun _ => kernel_nonneg _ _ _) hq
    _ = ∫ x in Set.Ioc (q*(1/1024)) (q*1024), kernel s t x := by
      unfold domain
      rw [← intervalIntegral.integral_of_le hab,
          ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab hqp.le),
          ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left]
    _ ≤ ∫ x in Set.Ioc (0:ℝ) 2048, kernel s t x :=
      setIntegral_mono_set (kernel_int _ _ _ _)
        (Filter.Eventually.of_forall fun _ => kernel_nonneg _ _ _)
        (Filter.Eventually.of_forall fun _ hx => hsubset hx)
    _ ≤ _ := by
      rw [kernel_long]
      linarith [kernel_unit s hs ht]

def average (s : Finset ℕ) (D x : ℝ) : ℝ :=
  ∫ t in Set.Ioc (0:ℝ) D, kernel s t x

theorem rect_int (s : Finset ℕ) (D q : ℝ) :
    Integrable (Function.uncurry fun x t => kernel s t (q*x))
      ((volume.restrict domain).prod (volume.restrict (Set.Ioc (0:ℝ) D))) := by
  have hx : Measurable (fun p : ℝ × ℝ => q * p.1) := measurable_fst.const_mul q
  exact inc_sq_integrable s hx (hx.add measurable_snd)

theorem average_int (s : Finset ℕ) (D q : ℝ) :
    Integrable (fun x => average s D (q*x)) (volume.restrict domain) :=
  (rect_int s D q).integral_prod_left

theorem average_bound (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    {D q : ℝ} (hD : 0 ≤ D) (hq : 1 ≤ q) (hq' : q ≤ 2) :
    (∫ x in domain, average s D (q*x)) ≤ D * (4096 * D * mass s) := by
  unfold average
  rw [integral_integral_swap (rect_int s D q)]
  calc
    _ ≤ ∫ _t in Set.Ioc (0:ℝ) D, 4096 * D * mass s := by
      refine setIntegral_mono_on (rect_int s D q).integral_prod_right
        (integrable_const _) measurableSet_Ioc ?_
      intro t ht
      refine (kernel_rescale s hs hq hq' ht.1.le).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by norm_num))
        (mass_nonneg _)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hD, smul_eq_mul]

private theorem time_int (s : Finset ℕ) (x a b : ℝ) :
    IntegrableOn (fun t => kernel s t x) (Set.Ioc a b) :=
  inc_sq_integrable s measurable_const (measurable_id.const_add x)

private theorem slide (s : Finset ℕ) (x : ℝ) {d D : ℝ} (hd : 0 ≤ d) (hd' : d ≤ D) :
    (∫ t in Set.Ioc (0:ℝ) D, kernel s (d+t) x) ≤ average s (2*D) x := by
  have hD := hd.trans hd'
  have hsubset : Set.Ioc (d+0) (d+D) ⊆ Set.Ioc (0:ℝ) (2*D) := by
    intro t ht
    rcases ht with ⟨ht1, ht2⟩
    exact ⟨by linarith, by linarith⟩
  have he : (∫ t in Set.Ioc (0:ℝ) D, kernel s (d+t) x) =
      ∫ t in Set.Ioc (d+0) (d+D), kernel s t x := by
    rw [← intervalIntegral.integral_of_le hD,
      ← intervalIntegral.integral_of_le (show d+0 ≤ d+D by linarith)]
    exact intervalIntegral.integral_comp_add_left (fun t => kernel s t x) d
  rw [he]
  exact setIntegral_mono_set (time_int s x _ _)
    (Filter.Eventually.of_forall fun _ => kernel_nonneg _ _ _)
    (Filter.Eventually.of_forall fun _ hx => hsubset hx)

theorem insert_point (s : Finset ℕ) {x y D : ℝ} (hx : x ≤ y) (hy : y-x ≤ D) :
    D * (inc s x y)^2 ≤ 2 * (average s (2*D) x + average s (2*D) y) := by
  have hd : 0 ≤ y-x := sub_nonneg.mpr hx
  have hD := hd.trans hy
  have h1 : Integrable (fun t => kernel s (y-x+t) x) (volume.restrict (Set.Ioc 0 D)) :=
    inc_sq_integrable s measurable_const ((measurable_id.const_add (y-x)).const_add x)
  have h2 : Integrable (fun t => kernel s t y) (volume.restrict (Set.Ioc 0 D)) :=
    time_int s y 0 D
  calc
    _ = ∫ _t in Set.Ioc (0:ℝ) D, (inc s x y)^2 := by
      rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hD, smul_eq_mul]
    _ ≤ ∫ t in Set.Ioc (0:ℝ) D, 2 * (kernel s (y-x+t) x + kernel s t y) := by
      refine integral_mono (integrable_const _) ((h1.add h2).const_mul 2) ?_
      intro t
      change (inc s x y)^2 ≤ 2 * (kernel s (y-x+t) x + kernel s t y)
      unfold kernel
      rw [show x+(y-x+t)=y+t by ring, ← inc_diff s x y (y+t)]
      nlinarith [sq_nonneg (inc s x (y+t) + inc s y (y+t))]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add h1 h2]
      have hy' := slide s y (le_refl 0) hD
      simp only [zero_add] at hy'
      exact mul_le_mul_of_nonneg_left (add_le_add (slide s x hd hy) hy') (by norm_num)

theorem block_bound (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    {q : ℝ} (hq : 1 ≤ q) (hq' : q ≤ 2) :
    (∫ x in domain, (inc s x (q*x))^2) ≤ 67108864 * (q-1) * mass s := by
  rcases hq.eq_or_lt with he|hq0
  · subst q
    simp [inc]
  let D := 1024 * (q-1)
  have hD : 0 < D := by dsimp [D]; linarith
  have h2D : 0 ≤ 2*D := by positivity
  have hi : Integrable (fun x => average s (2*D) x) (volume.restrict domain) := by
    simpa only [one_mul] using average_int s (2*D) 1
  have h1 : (∫ x in domain, average s (2*D) x) ≤ 2*D * (4096 * (2*D) * mass s) := by
    simpa only [one_mul] using average_bound s hs h2D (le_refl 1) (by norm_num)
  have hj : Integrable (fun x => (inc s x (q*x))^2) (volume.restrict domain) :=
    inc_sq_integrable s measurable_id (measurable_id.const_mul q)
  apply le_of_mul_le_mul_left _ hD
  calc
    _ = ∫ x in domain, D * (inc s x (q*x))^2 := (integral_const_mul D _).symm
    _ ≤ ∫ x in domain, 2 * (average s (2*D) x + average s (2*D) (q*x)) := by
      refine setIntegral_mono_on (hj.const_mul D)
        ((hi.add (average_int s (2*D) q)).const_mul 2) measurableSet_Ioc ?_
      intro x hx
      have hx0 : 0 ≤ x := le_trans (by norm_num) hx.1.le
      refine insert_point s (le_mul_of_one_le_left hx0 hq) ?_
      dsimp [D]
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hx.2)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hi (average_int s (2*D) q)]
      have h2 := average_bound s hs h2D hq hq'
      refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
      dsimp [D]
      ring

end Chan.Maximal
