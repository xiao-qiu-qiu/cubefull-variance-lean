import ChanBlockRatio
import ChanBlockWindow

/-!
# The mixed block estimate

Recover the exact floor difference on a finite logarithmic box, and apply the
autocorrelation bounds to its two axes. No integrality of the scale W is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
open MeasureTheory Set Filter
namespace Chan.Block

/-- Count every integer in the half-open interval, including an integral
right endpoint. The continuous part has exactly the corresponding length. -/
lemma D_interval {a b m n : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hmn : m ≤ n)
    (hnb : n ≤ b) :
    D a b ((Ioc m n).indicator (fun _ => (1 : ℝ))) = saw n - saw m := by
  have hm := ha.trans ham
  have hn := hm.trans hmn
  let U := Finset.Ioc ⌊m⌋₊ ⌊n⌋₊
  let S := Finset.Ioc ⌊a⌋₊ ⌊b⌋₊
  have hsub : U ⊆ S := Finset.Ioc_subset_Ioc (Nat.floor_mono ham) (Nat.floor_mono hnb)
  have he (j : ℕ) :
      (Ioc m n).indicator (fun _ => (1 : ℝ)) (j:ℝ) =
        (U : Set ℕ).indicator (fun _ => (1 : ℝ)) j := by
    have hmem : (j:ℝ) ∈ Ioc m n ↔ j ∈ (U : Set ℕ) := by
      simp only [U, Finset.mem_coe, Finset.mem_Ioc, Nat.floor_lt hm, Nat.le_floor_iff hn,
        mem_Ioc]
    simp only [indicator_apply, hmem]
  have hcount : (∑ j ∈ S, (Ioc m n).indicator (fun _ => (1 : ℝ)) (j:ℝ)) =
      (⌊n⌋₊ : ℝ) - (⌊m⌋₊ : ℝ) := by
    simp_rw [he]
    rw [Finset.sum_indicator_subset _ hsub, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hmn)]
  unfold D saw
  rw [hcount, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc ham hnb),
    setIntegral_const, Real.volume_real_Ioc_of_le hmn, smul_eq_mul,
    ← Int.natCast_floor_eq_floor hn, ← Int.natCast_floor_eq_floor hm]
  push_cast
  ring

lemma scale_lower {L W : ℝ} (hL : 1/2 ≤ L) (hW : 1 ≤ W) : 1/4 ≤ p32 (W*L) := by
  have hWL : 1/2 ≤ W*L := hL.trans (le_mul_of_one_le_left (by linarith) hW)
  calc
    (1:ℝ)/4 = (1/2:ℝ)^(2:ℝ) := by rw [Real.rpow_two]; norm_num
    _ ≤ (1/2:ℝ)^((3:ℝ)/2) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) hWL (by norm_num)

lemma scale_upper {L W u : ℝ} (hL : 0 < L) (hW : 0 < W) (hu : u ∈ Ioc L (2*L)) :
    p32 (W*u) ≤ 4 * p32 (W*L) := by
  have hu0 := hL.trans hu.1
  have hu1 : W*u ≤ 2*(W*L) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu.2 hW.le
  unfold p32
  calc
    _ ≤ (2*(W*L))^((3:ℝ)/2) := Real.rpow_le_rpow (by positivity) hu1 (by norm_num)
    _ = (2:ℝ)^((3:ℝ)/2) * (W*L)^((3:ℝ)/2) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := by rw [Real.rpow_two]; norm_num

def baseAxis (L W : ℝ) : Axis := logAxis L (2*L) (3/2) ((3/2)*Real.log W)

def countAxis (A : ℝ) : Axis := logAxis (A/16) (16*A) 1 0

lemma coordinate_window {t H u W v : ℝ} (ht : 0 < t) (hH : 0 < H)
    (hu : 0 < u) (hW : 0 < W) (hv : 0 < v) :
    window (Real.log (t+H) - Real.log t)
      (Real.log t + -((3/2)*Real.log u + (3/2)*Real.log W) + -(1*Real.log v + 0)) =
    (Ioc (t / p32 (W*u)) ((t+H) / p32 (W*u))).indicator (fun _ => (1:ℝ)) v := by
  have hp : 0 < p32 (W*u) := Real.rpow_pos_of_pos (by positivity) _
  have he (x : ℝ) (hx : 0 < x) :
      Real.log x + -((3/2)*Real.log u + (3/2)*Real.log W) = Real.log (x / p32 (W*u)) := by
    rw [Real.log_div hx.ne' hp.ne', p32, Real.log_rpow (by positivity),
      Real.log_mul hW.ne' hu.ne']
    ring
  have hs := sub_nonneg.mpr (Real.log_le_log ht (le_add_of_nonneg_right hH.le))
  rw [window_eq hs, one_mul, add_zero]
  have he' : Real.log t + -((3/2)*Real.log u + (3/2)*Real.log W) +
      (Real.log (t+H) - Real.log t) = Real.log ((t+H) / p32 (W*u)) := by
    rw [← he (t+H) (by positivity)]
    ring
  rw [he', he t ht]
  simp only [indicator_apply, mem_Ioc, Real.log_lt_log_iff (div_pos ht hp) hv,
    Real.log_le_log_iff hv (div_pos (add_pos ht hH) hp)]

lemma recover {T H L W t : ℝ} (hT : 0 < T) (hH : 0 < H) (hHT : H ≤ T)
    (hL : 0 < L) (hW : 0 < W) (ht : t ∈ Ioc T (T*Real.sqrt 2)) :
    let A := T / p32 (W*L)
    let G := profile (baseAxis L W) (countAxis A)
    G (Real.log (t+H)) - G (Real.log t) = D L (2*L) (fun u => df H (W*u) t) := by
  let A := T / p32 (W*L)
  have ht0 := hT.trans ht.1
  have hp : 0 < p32 (W*L) := Real.rpow_pos_of_pos (by positivity) _
  have hA : 0 < A := div_pos hT hp
  dsimp only
  have hd := profile_diff (baseAxis L W) (countAxis A)
    (Real.log (t+H) - Real.log t) (Real.log t)
  rw [add_sub_cancel] at hd
  rw [hd]
  apply D_congr hL.le
  intro u hu
  have hu0 := hL.trans hu.1
  have hp' : 0 < p32 (W*u) := Real.rpow_pos_of_pos (by positivity) _
  have hlo : A/16 ≤ t / p32 (W*u) := by
    rw [le_div_iff₀ hp']
    calc
      _ ≤ A/16 * (4 * p32 (W*L)) :=
        mul_le_mul_of_nonneg_left (scale_upper hL hW hu) (by positivity)
      _ = A * p32 (W*L) / 4 := by ring
      _ = T/4 := by rw [show A * p32 (W*L) = T from div_mul_cancel₀ T hp.ne']
      _ ≤ _ := by linarith [ht.1]
  have hhi : (t+H) / p32 (W*u) ≤ 16*A := by
    have ht2 : t ≤ 2*T := by
      linarith [ht.2, mul_le_mul_of_nonneg_left sqrt_two_le hT.le]
    have hpu : p32 (W*L) ≤ p32 (W*u) :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hu.1.le hW.le) (by norm_num)
    calc
      _ ≤ (16*T) / p32 (W*L) :=
        div_le_div₀ (by positivity) (by linarith) hp hpu
      _ = 16*A := by dsimp [A]; ring
  have hmn : t/p32 (W*u) ≤ (t+H)/p32 (W*u) :=
    div_le_div_of_nonneg_right (by linarith) hp'.le
  refine Eq.trans ?_ (D_interval (show 0 ≤ A/16 by positivity) hlo hmn hhi)
  apply D_congr (show 0 ≤ A/16 by positivity)
  intro v hv
  exact coordinate_window ht0 hH hu0 hW (lt_trans (show 0 < A/16 by positivity) hv.1)

end Chan.Block

namespace Chan
open Block

/-- The squared, weighted discrepancy in a single multiplicative block. -/
theorem block_bound (hr : RatioBound) : BlockBound := by
  obtain ⟨C, hC, hratio⟩ := hr
  refine ⟨96 * 2048 * C * 4 * 64^3 * 2 * 16, by positivity, ?_⟩
  intro T H L W hT hH hHT hL hW hp
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < L := by linarith
  have hW0 : 0 < W := by linarith
  have hh : H / T ≤ 1/16 := by rw [div_le_iff₀ hT0]; linarith
  have hHT' : H ≤ T := by linarith
  let A := T / p32 (W*L)
  have hlow := scale_lower hL hW
  have hp0 : 0 < p32 (W*L) := by linarith
  have ha : 1/16 ≤ A := (le_div_iff₀ hp0).mpr (by linarith)
  have ha' : A ≤ 4*T := (div_le_iff₀ hp0).mpr (by nlinarith)
  let G := profile (baseAxis L W) (countAxis A)
  have he : energy T (fun t => D L (2*L) (fun u => df H (W*u) t)) =
      energy T (fun t => G (Real.log (t+H)) - G (Real.log t)) := by
    unfold energy
    refine congrArg (fun z : ℝ => z / T^2) (setIntegral_congr_fun measurableSet_Ioc ?_)
    intro t ht
    have heq : G (Real.log (t+H)) - G (Real.log t) =
        D L (2*L) (fun u => df H (W*u) t) := recover hT0 hH hHT' hL0 hW0 ht
    exact congrArg (fun z : ℝ => 2*t*z^2) heq.symm
  rw [he]
  calc
    _ ≤ 96 * (coeff C (H/T) T L * (2*L) * (16*A)) := by
      apply moving_bound (profile_test (baseAxis L W) (countAxis A)) hT0 hH hHT'
      intro s hs
      refine ⟨profile_int _ _ hs.1.le, ?_⟩
      apply profile_le (baseAxis L W) (countAxis A) hs.1.le (by positivity : 0 < 2*L)
        (by linarith : 0 < 16*A)
      · exact corr_le ((3/2)*Real.log W) hC hratio hT0 hL0 hh hs.1.le hs.2 hL0
          (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      · exact corr_le 0 hC hratio hT0 hL0 hh hs.1.le hs.2
          (by linarith : 0 < A/16) (by linarith) (by linarith) (by linarith)
          (by linarith) (by norm_num) (by norm_num)
    _ = _ := by unfold coeff; dsimp [A]; ring

end Chan
