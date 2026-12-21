import CubicLocalAmplitude
import CubicLogRoot

/-! # The two-term action at a saddle, with its normalized error -/

noncomputable section
open Set Chan.Transition
open scoped Real
namespace Chan.Cubic.LogDiff

def radius (U : ℕ) := (U:ℝ)^((5:ℝ)/11)
def tailSize (P : ℝ) (U : ℕ) := 2*π*(P^20 / (radius U*smoothWidth U))

def exactPair (U : ℕ) (ξ θ L a b : ℝ) (h k n : ℕ) :=
  let t := ξ*n
  let z := point t h k
  if z ∈ Ioc a (b-h) then
    exponential (θ*h) * ((triangle (smoothWidth U) ξ h z:ℂ)*bare t h k) / (L:ℂ)
  else 0

variable {P ξ L a b t m : ℝ} {U h k n : ℕ}

lemma radius_pos (hu : 1 ≤ U) : 0 < radius U := by unfold radius; positivity

lemma tail_pos (hp : 0 < P) (hu : 1 ≤ U) : 0 < tailSize P U := by
  have := radius_pos hu
  have hg := zero_lt_one.trans_le (width_one hu)
  unfold tailSize
  positivity

private lemma powers (hu : 1 ≤ U) :
    radius U^13 * smoothWidth U^4 = (U:ℝ)^7 := by
  have h : 0 < (U:ℝ) := by positivity
  unfold radius smoothWidth
  rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_mul_natCast h.le, ← Real.rpow_add h,
    show (5:ℝ)/11*↑(13:ℕ)+3/11*↑(4:ℕ) = ↑(7:ℕ) by norm_num,Real.rpow_natCast]

private lemma taylor_size (hp : 1 ≤ P) (hu : 1 ≤ U) (ht : times P U t)
    (hm : 0 < m) (hm' : m ≤ ceilingM P U) :
    unitSize P U m * (m^2*Real.sqrt m/(320*t*Real.sqrt t)) ≤
      P^20/(radius U*smoothWidth U) := by
  have hP := zero_lt_one.trans_le hp
  have hU : (0:ℝ) < U := by positivity
  have ht0 := (div_pos hU hP).trans_le ht.1
  have hg := zero_lt_one.trans_le (width_one hu)
  have hd := radius_pos hu
  have hv := fourth_pos (mul_pos hU hm)
  have hs : m^9 * radius U^4 * smoothWidth U^4 ≤ P^63 * (U:ℝ)^7 := by
    calc
      _ ≤ (P^7*radius U)^9 * radius U^4 * smoothWidth U^4 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hm' 9) (by positivity))
          (by positivity)
      _ = _ := by rw [← powers hu]; ring
  have ht' : (U:ℝ)^6 ≤ (P*t)^6 := by
    apply pow_le_pow_left₀ hU.le
    rw [mul_comm]
    exact (div_le_iff₀ hP).mp ht.1
  have hj : P^8*m^10*radius U^4*smoothWidth U^4 ≤ P^80*(U*m)*t^6 := by
    calc
      _ = P^8*m*(m^9*radius U^4*smoothWidth U^4) := by ring
      _ ≤ P^8*m*(P^63*(U:ℝ)^7) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = P^71*m*U*(U:ℝ)^6 := by ring
      _ ≤ P^71*m*U*(P*t)^6 := mul_le_mul_of_nonneg_left ht' (by positivity)
      _ = P^77*(U*m)*t^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by decide)) (by positivity))
        (by positivity)
  unfold unitSize
  refine le_trans (b := P^2/fourth (U*m)*(m^2*Real.sqrt m/(t*Real.sqrt t))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  simp only [mul_pow,fourth_pow (mul_pos hU hm).le]
  have he (x : ℝ) (hx : 0 < x) : Real.sqrt x^4 = x^2 := by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt hx.le]
  rw [he m hm,he t ht0]
  linarith only [hj]

lemma exactPair_eq (U : ℕ) (ξ θ L a b : ℝ) (h k n : ℕ) :
    exactPair U ξ θ L a b h k n =
      (weight U ξ L a b h k n:ℂ) *
        exponential (θ*h + (phase (ξ*n) h (point (ξ*n) h k) + k*point (ξ*n) h k + 1/8)) := by
  simp only [exactPair,weight]
  split
  · unfold amp bare
    dsimp only
    rw [exp_add (θ*h),Complex.ofReal_div,Complex.ofReal_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simp

namespace Box
variable (H : Box P U ξ L a b)
include H

lemma pair_error (θ : ℝ) (hn : n ∈ wideBand U) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hm : h*k ≤ cap P U) :
    ‖exactPair U ξ θ L a b h k n -
      pair U ξ θ L a b h k n * exponential (radicalPhase ξ (h*k) n)‖ ≤ tailSize P U := by
  have hξ := H.xpos
  have hn' := (band_mem H.hu hn).1
  have ht := H.time hn'
  have ht0 := H.tpos ht
  have hh0 : 0 < (h:ℝ) := by positivity
  have hk0 : 0 < (k:ℝ) := by positivity
  have hm0 := mul_pos hh0 hk0
  have hmc : h*(k:ℝ) ≤ ceilingM P U := by
    rw [← Nat.cast_mul]
    exact (Nat.le_floor_iff' (by positivity : h*k ≠ 0)).mp hm
  let z := point (ξ*n) h k
  have hact := root_action ht0 hh0 hk0 (point_pos ht0 hh0 hk0) (point_speed ht0 hh0 hk0)
  have he : radicalPhase ξ (h*k) n =
      2 * Real.sqrt (ξ*n) * Real.sqrt (h*k:ℝ) +
      (h*k:ℝ)*Real.sqrt (h*k:ℝ)/(12*Real.sqrt (ξ*n)) := by
    rw [radicalPhase,Real.sqrt_mul hξ.le,Nat.cast_mul]
    ring
  have hd : |θ*h+(phase (ξ*n) h z + k*z + 1/8) -
      (θ*h - h*(k:ℝ)/2 + 1/8 + radicalPhase ξ (h*k) n)| ≤
      (h*k:ℝ)^2*Real.sqrt (h*k:ℝ)/(320*(ξ*n)*Real.sqrt (ξ*n)) := by
    rw [he]
    convert hact using 2
    unfold phase z
    ring
  rw [exactPair_eq,pair,mul_assoc,← exp_add,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs]
  have hw : |weight U ξ L a b h k n| ≤ unitSize P U (h*k) := by
    have hw := H.pair_size θ hn' hh hk hm0 le_rfl
    rwa [pair,norm_mul,exp_norm,mul_one,Complex.norm_real,Real.norm_eq_abs] at hw
  refine (mul_le_mul hw ((Fresnel.phase_sub_le _ _).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))) (norm_nonneg _)
    (unitSize_pos H.ppos H.hu hm0).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (taylor_size H.p1 H.hu ht hm0 hmc) (by positivity)

end Box
end Chan.Cubic.LogDiff
