import ChanFourierSeries
import ChanFourierWeight
import Mathlib.MeasureTheory.Function.Floor

/-!
Lift the one-period square error to the actual window. The approximation is
indexed by the positive Fourier multiple first, then by the squarefree base.
-/

noncomputable section
open Real MeasureTheory Filter Finset
open scoped Real Topology

namespace Chan.SmallFourier

def bases (R : ℝ) : Finset ℕ := sf ⌊R^41⌋₊

def cutoff (R : ℝ) : ℕ := ⌊R^46⌋₊

def modes (R : ℝ) : Finset ℕ := Icc 1 (cutoff R)

def freq (b m : ℕ) : ℝ := (m:ℝ) / p32 b

def atom (H : ℝ) (b m : ℕ) (t : ℝ) : ℝ :=
  amplitude (H / p32 b) m * wave H (freq b m) t

def approx (R t : ℝ) : ℝ := ∑ m ∈ modes R, ∑ b ∈ bases R, atom (R^60) b m t

def truncDiag (R : ℝ) : ℝ :=
  ∑ m ∈ modes R, ∑ b ∈ bases R, amplitude (R^60 / p32 b) m ^ 2 / 2

theorem continuous_atom (H : ℝ) (b m : ℕ) : Continuous (atom H b m) :=
  continuous_const.mul (continuous_wave _ _)

theorem continuous_approx (R : ℝ) : Continuous (approx R) := by
  unfold approx atom wave
  fun_prop

theorem cutoff_bound {R : ℝ} (hR : 2 ≤ R) :
    1 ≤ cutoff R ∧ R^46 ≤ 2*(cutoff R : ℝ) := by
  have h1 : 1 ≤ R^46 := one_le_pow₀ (by linarith)
  have hc : 1 ≤ cutoff R := Nat.floor_pos.mpr h1
  have hc' : (1:ℝ) ≤ cutoff R := by exact_mod_cast hc
  exact ⟨hc, by unfold cutoff at *; linarith [Nat.lt_floor_add_one (R^46)]⟩

theorem base_card {R : ℝ} (hR : 0 ≤ R) : ((bases R).card:ℝ) ≤ R^41 := by
  have h : (bases R).card ≤ ⌊R^41⌋₊ := by
    unfold bases sf
    exact (card_filter_le _ _).trans (by simp)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

theorem period_bounds {R : ℝ} (hR : 2 ≤ R) {b : ℕ} (hb : b ∈ bases R) :
    0 < p32 b ∧ p32 b ≤ R^62 := by
  have hb' := mem_Icc.mp (mem_filter.mp hb).1
  have hp : (0:ℝ) < b := by exact_mod_cast hb'.1
  have hR0 : 0 < R := by linarith
  have hbR : (b:ℝ) ≤ R^41 := (Nat.cast_le.mpr hb'.2).trans (Nat.floor_le (by positivity))
  unfold p32
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (R^41) ^ ((3:ℝ)/2) := Real.rpow_le_rpow hp.le hbR (by norm_num)
    _ = R ^ ((41:ℝ)*(3/2)) := by
      rw [Real.rpow_mul hR0.le, show (41:ℝ) = ↑(41:ℕ) by norm_num, Real.rpow_natCast]
    _ ≤ R^62 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

theorem mode_bounds {R : ℝ} {m : ℕ} (hm : m ∈ modes R) :
    1 ≤ m ∧ (m:ℝ) ≤ R^46 :=
  ⟨(mem_Icc.mp hm).1, (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans (Nat.floor_le (by positivity))⟩

theorem poly_shift (H p t : ℝ) (M : ℕ) :
    poly M ((t+H)/p) - poly M (t/p) =
      ∑ m ∈ Icc 1 M, amplitude (H/p) m * wave H (m/p) t := by
  unfold poly
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  rw [← mul_sub, sine, sine, sin_sub_sin, amplitude, wave]
  rw [show (2*π*m*((t+H)/p) - 2*π*m*(t/p))/2 = π*m*(H/p) by ring,
    show (2*π*m*((t+H)/p) + 2*π*m*(t/p))/2 = 2*π*(m/p)*(t+H/2) by ring]
  ring

theorem error_expansion (R t : ℝ) :
    small R t - approx R t = ∑ b ∈ bases R,
      (resid (cutoff R) (t/p32 b + R^60/p32 b) - resid (cutoff R) (t/p32 b)) := by
  unfold approx
  rw [sum_comm]
  change (∑ b ∈ bases R, df (R^60) b t) - _ = _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  unfold atom freq modes df resid
  rw [← poly_shift, ← add_div]
  ring

private theorem measurable_saw : Measurable saw := by
  have h : saw = fun t => -Int.fract t := by
    funext t
    rw [saw, Int.fract, neg_sub]
  rw [h]
  exact measurable_fract.neg

private theorem abs_saw (t : ℝ) : |saw t| ≤ 1 := by
  rw [saw, abs_sub_comm]
  exact (abs_of_nonneg (Int.fract_nonneg t)).le.trans (Int.fract_lt_one t).le

theorem int_sq_of_bound {f : ℝ → ℝ} (hf : Measurable f) (c : ℝ)
    (hb : ∀ t, |f t| ≤ c) (a b : ℝ) :
    IntervalIntegrable (fun t => f t ^ 2) volume a b := by
  apply (intervalIntegrable_const (c := c^2)).mono_fun' (by fun_prop)
  apply Eventually.of_forall
  intro t
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f t)), sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (hb t) 2

theorem small_int (R a b : ℝ) :
    IntervalIntegrable (fun t => small R t ^ 2) volume a b := by
  apply int_sq_of_bound _ ((bases R).card * (2:ℝ))
  · intro t
    unfold small
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _b ∈ bases R, (2:ℝ) := by
        apply sum_le_sum
        intro i _
        unfold df
        exact (abs_sub _ _).trans ((add_le_add (abs_saw _) (abs_saw _)).trans (by norm_num))
      _ = _ := by simp
  · unfold small df
    have := measurable_saw
    fun_prop

theorem error_int (R a b : ℝ) :
    IntervalIntegrable (fun t => (small R t - approx R t)^2) volume a b := by
  have hh : Measurable (small R) := by
    unfold small df
    have := measurable_saw
    fun_prop
  have hg := continuous_approx R
  have h : IntervalIntegrable (fun t => 2 * (small R t)^2 + 2 * (approx R t)^2) volume a b :=
    ((small_int R a b).const_mul _).add (Continuous.intervalIntegrable (by fun_prop) _ _)
  apply h.mono_fun' (by fun_prop)
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (small R t + approx R t)]

theorem resid_sq_int {g : ℝ → ℝ} (hg : Continuous g) (M : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => resid M (g t) ^ 2) volume a b := by
  have h : Measurable (fun t => resid M (g t)) :=
    ((measurable_saw.comp hg.measurable).add measurable_const).sub
      ((continuous_poly M).comp hg).measurable
  have hi : IntervalIntegrable (fun t => (2 + |poly M (g t)|)^2) volume a b := by
    have hp := continuous_poly M
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  apply hi.mono_fun' (h.pow_const 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (resid M (g t))]
  apply pow_le_pow_left₀ (abs_nonneg _)
  unfold resid
  apply (abs_sub _ _).trans
  have ha : |(1:ℝ)/2| = 1/2 := by norm_num
  apply add_le_add _ le_rfl
  exact (abs_add_le _ _).trans (by linarith [abs_saw (g t)])

theorem avg_resid_sq {M : ℕ} (hM : 1 ≤ M) {T p : ℝ} (hp : 0 < p) (hpT : p ≤ T)
    (d : ℝ) : avg T (fun t => resid M (t/p+d) ^ 2) ≤ 8 * (1 / M : ℝ) := by
  apply avg_periodic_bound (f := fun x => resid M x ^ 2) hp hpT
  · intro x
    simp only [periodic_resid M x]
  · exact fun a b => resid_sq_int (g := fun x => x) continuous_id _ a b
  · exact fun x => sq_nonneg _
  · positivity
  · exact resid_sq_mean hM
  · exact resid_sq_int (g := fun x => x/p+d) (by fun_prop) _ _ _

theorem error_cost {R T : ℝ} (hR : 2 ≤ R) (hRT : R^120 ≤ T) :
    energy T (fun t => small R t - approx R t) ≤ 64 * R^36 := by
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hRT
  let M := cutoff R
  let B := bases R
  have hc := cutoff_bound hR
  let e := fun (b : ℕ) (t : ℝ) =>
    2 * resid M (t/p32 b + R^60/p32 b) ^ 2 + 2 * resid M (t/p32 b + 0) ^ 2
  have hi (b : ℕ) (d : ℝ) : IntervalIntegrable
      (fun t => resid M (t/p32 b + d) ^ 2) volume T (T*√2) :=
    resid_sq_int (g := fun x => x/p32 b+d) (by fun_prop) _ _ _
  have he (b : ℕ) : IntervalIntegrable (e b) volume T (T*√2) :=
    ((hi b _).const_mul _).add ((hi b _).const_mul _)
  have hsum : IntervalIntegrable (fun t => ∑ b ∈ B, e b t) volume T (T*√2) := by
    convert IntervalIntegrable.sum B (f := e) (fun b _ => he b) using 1
    funext t
    rw [Finset.sum_apply]
  have hbound (b : ℕ) (hb : b ∈ B) : avg T (e b) ≤ 32 / M := by
    obtain ⟨hp, hle⟩ := period_bounds hR hb
    have h : p32 b ≤ T := hle.trans ((pow_le_pow_right₀ hR1 (by norm_num : 62 ≤ 120)).trans hRT)
    unfold e
    rw [avg_add ((hi b _).const_mul _) ((hi b _).const_mul _), avg_mul, avg_mul]
    have h₁ := avg_resid_sq hc.1 hp h (R^60 / p32 b)
    have h₂ := avg_resid_sq hc.1 hp h 0
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
    unfold M
    ring
  rw [energy_avg hT]
  calc
    _ ≤ avg T (fun t => (B.card:ℝ) * ∑ b ∈ B, e b t) := by
      apply avg_mono hT (error_int R _ _) (hsum.const_mul _)
      intro t
      simp only [error_expansion]
      let f := fun b : ℕ =>
        resid M (t/p32 b + R^60/p32 b) - resid M (t/p32 b)
      have hh := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) f
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hh
      apply hh.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro b _
      simp only [f, e, add_zero]
      have hsq (x y : ℝ) : (x-y)^2 ≤ 2*x^2 + 2*y^2 := by
        nlinarith only [sq_nonneg (x+y)]
      exact hsq _ _
    _ ≤ (B.card:ℝ) * ∑ _b ∈ B, (32 / M : ℝ) := by
      rw [avg_mul, avg_sum B e (fun b _ => he b)]
      exact mul_le_mul_of_nonneg_left (sum_le_sum hbound) (by positivity)
    _ ≤ R^41 * (R^41 * (32 / M : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]
      have hcard : (B.card:ℝ) ≤ R^41 := base_card hR0.le
      gcongr
    _ ≤ 64 * R^36 := by
      have hm : (0:ℝ) < M := by exact_mod_cast hc.1
      have hc' : R^46 ≤ 2 * (M:ℝ) := hc.2
      calc
        _ = (32 * R^36) * (R^46 / M) := by ring
        _ ≤ (32 * R^36) * 2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).mpr hc')
          (by positivity)
        _ = _ := by ring

end Chan.SmallFourier
