import CubicAxisRaw
import CubicStationary

/-!
# The reflected logarithmic phase and its saddles

Reflection makes the stationary indices positive. Both half-open conventions
have the same interior and each contributes at most one endpoint. At the
saddle the phase splits into a constant and a logarithm of the positive mode.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chan.Cubic.Exchange
open Transition

private def interior (a b : ℝ) : Finset ℤ :=
  (Ioc ⌊a⌋ ⌊b⌋).filter fun k => (k : ℝ) < b

private lemma mem_interior {a b : ℝ} {k : ℤ} :
    k ∈ interior a b ↔ a < k ∧ (k : ℝ) < b := by
  simp only [interior, mem_filter, mem_Ioc, Int.floor_lt, Int.le_floor]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

private lemma endpoint (a b : ℝ) (f : ℤ → ℂ) (hf : ∀ i, ‖f i‖ = 1) :
    ‖(∑ i ∈ Ioc ⌊a⌋ ⌊b⌋, f i) - ∑ i ∈ interior a b, f i‖ ≤ 1 := by
  let s := Ioc ⌊a⌋ ⌊b⌋
  let p (i : ℤ) := (i : ℝ) < b
  have he (i : ℤ) (hi : i ∈ s.filter (fun i => ¬p i)) : (i : ℝ) = b := by
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    exact (Int.le_floor.mp (mem_Ioc.mp hi).2).antisymm (le_of_not_gt hp)
  have ht : (s.filter (fun i => ¬p i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact Int.cast_injective (α := ℝ) ((he i hi).trans (he j hj).symm)
  change ‖(∑ i ∈ s, f i) - ∑ i ∈ s.filter p, f i‖ ≤ 1
  rw [← sum_filter_add_sum_filter_not s p, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  simp only [hf, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast ht

def phase (v x : ℝ) := -v * Real.log x
def slope (v x : ℝ) := -v / x
def bend (v x : ℝ) := v / x ^ 2
def curvature (v L : ℝ) := v / (16 * L) ^ 2
def param (ξ : ℝ) := 536870912 + 256 / ξ

lemma reflected {a b : ℝ} (ha : 0 ≤ a) (ξ r : ℝ) :
    ‖dir ξ r a b‖ ≤
      ‖∑ k ∈ Ioc ⌊-b⌋ ⌊-a⌋, exponential (phase (ξ * r) k)‖ + 2 := by
  let f (k : ℤ) := exponential (phase (ξ * r) k)
  have hf (k : ℤ) : ‖f k‖ = 1 := exp_norm _
  have he : (∑ k ∈ Ioc ⌊a⌋ ⌊b⌋, f k) = conj (dir ξ r a b) := by
    rw [sum_int_lattice ha, dir, map_sum]
    simp only [f, phase, Int.cast_natCast, neg_mul, exp_neg]
  have hi : (∑ i ∈ interior a b, f i) = ∑ i ∈ interior (-b) (-a), f i := by
    refine sum_bij' (fun i _ => -i) (fun i _ => -i) ?_ ?_
      (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) ?_
    · intro i h
      obtain ⟨h1, h2⟩ := mem_interior.mp h
      exact mem_interior.mpr (by rw [Int.cast_neg]; exact ⟨neg_lt_neg h2, neg_lt_neg h1⟩)
    · intro i h
      obtain ⟨h1, h2⟩ := mem_interior.mp h
      exact mem_interior.mpr (by rw [Int.cast_neg]; constructor <;> linarith)
    · intro i _
      simp only [f, phase, Int.cast_neg, Real.log_neg_eq_log]
  have h := (norm_sub_norm_le _ _).trans (endpoint a b f hf)
  have h' := (norm_sub_norm_le _ _).trans
    ((norm_sub_rev _ _).le.trans (endpoint (-b) (-a) f hf))
  rw [he, Complex.norm_conj, hi] at h
  change ‖dir ξ r a b‖ ≤ ‖∑ k ∈ Ioc ⌊-b⌋ ⌊-a⌋, f k‖ + 2
  linarith only [h, h']

variable {a b L ξ v x y : ℝ}

lemma control_param (hξ : 0 < ξ) : 536870912 ≤ param ξ :=
  le_add_of_nonneg_right (by positivity)

lemma bounds_neg (box : LogBox (1/16) 16 L a b) (hx : x ∈ Set.Icc (-b) (-a)) :
    0 < -x ∧ L/16 ≤ -x ∧ -x ≤ 16 * L := by
  have hp := box_left box
  exact ⟨by linarith [hx.2], by linarith [hx.2, box.lo], by linarith [hx.1, box.hi]⟩

private lemma bend_lip (hξ : 0 < ξ) (hv : 0 < v) (box : LogBox (1/16) 16 L a b)
    (hx : x ∈ Set.Icc (-b) (-a)) (hy : y ∈ Set.Icc (-b) (-a)) :
    |bend v x - bend v y| ≤ param ξ * curvature v L / L * |x - y| := by
  obtain ⟨hx0, hl, hu⟩ := bounds_neg box hx
  obtain ⟨hy0, hl', hu'⟩ := bounds_neg box hy
  have hx' : x ≠ 0 := by linarith
  have hy' : y ≠ 0 := by linarith
  have hL := box.scale
  have he : bend v x - bend v y =
      v * (-x + -y) / ((-x)^2 * (-y)^2) * (x-y) := by
    unfold bend
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ v * (32 * L) / ((L / 16)^2 * (L / 16)^2) := by
      apply div_le_div₀ (by positivity) _ (by positivity) _
      · exact mul_le_mul_of_nonneg_left (by linarith only [hu, hu']) hv.le
      · gcongr
    _ = 536870912 * curvature v L / L := by
      unfold curvature
      field_simp
      ring
    _ ≤ _ := by
      have := control_param hξ
      unfold curvature
      gcongr

lemma reflected_curve (hξ : 0 < ξ) (hL : 1 ≤ L) (box : LogBox (1/16) 16 L a b)
    (hlo : ξ * L ≤ v) :
    Curved (-b) (-a) L (curvature v L) (param ξ) (phase v) (slope v) (bend v) := by
  have hp := box.scale
  have hv := (mul_pos hξ hp).trans_le hlo
  have hk := control_param hξ
  have hk' : 1 ≤ param ξ := by linarith
  have hne (x : ℝ) (hx : x ∈ Set.Icc (-b) (-a)) : x ≠ 0 := by
    linarith [(bounds_neg box hx).1]
  refine ⟨neg_le_neg box.span, hL, by unfold curvature; positivity, hk', ?_, ?_,
    fun x hx => log_deriv v (hne x hx), fun x hx => slope_deriv v (hne x hx),
    ?_, ?_, fun _ hx _ hy => bend_lip hξ hv box hx hy⟩
  · linarith only [box.hi, box_left box, hp, mul_le_mul_of_nonneg_right hk hp.le]
  · calc
      _ ≤ 1 / (256 / ξ) :=
        one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left (by norm_num))
      _ = ξ * L / (16 * L)^2 * L := by field_simp; norm_num
      _ ≤ _ := by unfold curvature; gcongr
  · intro x hx
    obtain ⟨hx0, _, hu⟩ := bounds_neg box hx
    unfold curvature bend
    rw [← neg_sq x]
    exact div_le_div_of_nonneg_left hv.le (by positivity) (pow_le_pow_left₀ hx0.le hu 2)
  · intro x hx
    obtain ⟨_, hl, _⟩ := bounds_neg box hx
    calc
      _ ≤ v / (L/16)^2 := by
        unfold bend
        rw [← neg_sq x]
        exact div_le_div_of_nonneg_left hv.le (by positivity) (pow_le_pow_left₀ (by positivity) hl 2)
      _ = 65536 * curvature v L := by unfold curvature; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hk]) (by unfold curvature; positivity)

end Chan.Cubic.Exchange

namespace Chan.Cubic.Exchange
open Transition

def offset (v : ℝ) := -v * Real.log v + v + 1/8

def saddle (a b v : ℝ) (k : ℤ) : ℂ :=
  let z := root (-b) (-a) (slope v) k
  exponential (phase v z - k * z + 1 / 8) / (Real.sqrt (bend v z) : ℂ)

def amplitude (v : ℝ) (i : ℕ) : ℝ := Real.sqrt v / i

def dualSum (a b v : ℝ) : ℂ :=
  ∑ i ∈ lattice (v / b) (v / a), (amplitude v i : ℂ) * exponential (v * Real.log i)

variable {a b L v P : ℝ}

private lemma at_saddle {z : ℝ} {k : ℕ} (hv : 0 < v) (hz : 0 < -z)
    (hk : 0 < k) (he : slope v z = k) :
    exponential (phase v z - k * z + 1 / 8) / (Real.sqrt (bend v z) : ℂ) =
      exponential (offset v) * ((amplitude v k : ℂ) * exponential (v * Real.log k)) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hz' : z ≠ 0 := by linarith
  have hp : -v = k * z := (div_eq_iff hz').mp he
  have hu : -z = v / k := by rw [eq_div_iff hk'.ne']; linarith only [hp]
  have hl : Real.log z = Real.log v - Real.log k := by
    rw [← Real.log_neg_eq_log z, hu, Real.log_div hv.ne' hk'.ne']
  have hphase : phase v z - k * z + 1 / 8 = offset v + v * Real.log k := by
    rw [phase, offset, hl, ← hp]
    ring
  have hinv : (Real.sqrt (bend v z))⁻¹ = amplitude v k := by
    rw [bend, amplitude, Real.sqrt_div hv.le, Real.sqrt_sq_eq_abs, abs_of_neg (by linarith : z < 0),
      inv_div, div_eq_div_iff (by positivity) hk'.ne', Real.mul_self_sqrt hv.le]
    linarith only [hp]
  rw [hphase, exp_add, div_eq_mul_inv, ← Complex.ofReal_inv, hinv]
  ring

lemma norm_saddle (hv : 0 < v) (box : LogBox (1/16) 16 L a b)
    (hc : Curved (-b) (-a) L (curvature v L) P (phase v) (slope v) (bend v)) :
    ‖∑ k ∈ Ioc ⌊slope v (-b)⌋ ⌊slope v (-a)⌋, saddle a b v k‖ = ‖dualSum a b v‖ := by
  have ha := box_left box
  have hb := ha.trans_le box.span
  have h₁ : slope v (-b) = v / b := neg_div_neg_eq _ _
  have h₂ : slope v (-a) = v / a := neg_div_neg_eq _ _
  have he : (∑ k ∈ Ioc ⌊slope v (-b)⌋ ⌊slope v (-a)⌋, saddle a b v k) =
      exponential (offset v) * dualSum a b v := by
    rw [h₁, h₂, sum_int_lattice (by positivity), dualSum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi0, hl, hu⟩ := dp_lattice_bounds hi
    have hk : (i : ℤ) ∈ Ioc ⌊slope v (-b)⌋ ⌊slope v (-a)⌋ := by
      rw [h₁, h₂, mem_Ioc, Int.floor_lt, Int.le_floor, Int.cast_natCast]
      exact ⟨hl, hu⟩
    obtain ⟨hz, hp⟩ := root_spec hc hk
    have hz' := (bounds_neg box (Set.Ioc_subset_Icc_self hz)).1
    rw [Int.cast_natCast] at hp
    simp only [saddle, Int.cast_natCast]
    exact at_saddle hv hz' hi0 hp
  rw [he, norm_mul, exp_norm, one_mul]

lemma dual_interval {U n : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (hu : 1 ≤ U) (hn : n ∈ band U)
    (box : LogBox (1/16) 16 L a b) :
    ξ / 16 * (U / L) ≤ ξ * n / b ∧ ξ * n / a ≤ 32 * ξ * (U / L) := by
  have hL := box.scale
  have ha := box_left box
  have hb := ha.trans_le box.span
  obtain ⟨_, hnu, hn'⟩ := band_size hu hn
  constructor
  · calc
      _ = ξ * U / (16 * L) := by ring
      _ ≤ _ := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnu hξ.le) hb box.hi
  · calc
      _ ≤ ξ * (2 * U) / (1 / 16 * L) := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hn'.le hξ.le) (by positivity) box.lo
      _ = _ := by ring

lemma dual_size {U : ℕ} {ξ : ℝ} (hs : ξ ≤ 1/128) (hu : 1 ≤ U)
    (hl : 1 ≤ L) : 32 * ξ * (U / L) < (U : ℝ) := by
  have hu' : (1:ℝ) ≤ U := by exact_mod_cast hu
  have hk := div_le_self (Nat.cast_nonneg U) hl
  have h := mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ U / L by positivity)
  linarith only [h, hk, hu']

lemma amplitude_bound {U n i : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (hs : ξ ≤ 1/128)
    (hu : 1 ≤ U) (hn : n ∈ band U) (hL : 0 < L) {K : ℝ} (hk : K = U / L)
    (hi : ξ / 16 * K < i) :
    amplitude (ξ * n) i ≤ (32 / ξ) * Real.sqrt L / Real.sqrt K := by
  obtain ⟨h1, _, hn'⟩ := band_size hu hn
  have hk' : 0 < K := by rw [hk]; positivity
  have hsqrt : Real.sqrt (ξ * n) ≤ 2 * Real.sqrt U := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, by linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n),
      hn', h1]⟩
  have he : Real.sqrt (U : ℝ) = Real.sqrt K * Real.sqrt L := by
    rw [← Real.sqrt_mul hk'.le, hk, div_mul_cancel₀ _ hL.ne']
  calc
    _ ≤ 2 * Real.sqrt U / (ξ / 16 * K) :=
      div_le_div₀ (by positivity) hsqrt (by positivity) hi.le
    _ = _ := by
      rw [he, div_eq_div_iff (by positivity) (by positivity)]
      calc
        _ = 2 * Real.sqrt L * (Real.sqrt K * Real.sqrt K) := by ring
        _ = _ := by
          rw [Real.mul_self_sqrt hk'.le, mul_mul_mul_comm (32 / ξ) _ (ξ / 16) _,
            show 32 / ξ * (ξ / 16) = 2 by field_simp; norm_num]
          ring

end Chan.Cubic.Exchange
