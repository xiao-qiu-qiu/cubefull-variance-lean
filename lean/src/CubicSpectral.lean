import CubicArc
import CubicSupport
import ChanBlockWindow

/-! A trilinear estimate for real windows in terms of finite Fourier sums. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic
open Block

def cost (A B C : Axis) (J : ℝ) (n : ℕ) : ℝ :=
  (‖symb B (n/256)‖^2 * ‖symb A (n/256)‖^2 * ‖atoms C (n/256)‖^2) /
    (max J n)^2

theorem triple_spectral {A B C : Axis} {J M s : ℝ} (ha : Narrow A) (hb : Narrow B)
    (hc : Narrow C) (hj : 1 ≤ J) (hs : 0 ≤ s) (hs' : s ≤ 2/J)
    (hm : ∀ N, (∑ n ∈ Finset.range N, cost A B C J n) ≤ M) :
    Integrable (fun x => move (triple A B C step) x s) ∧
    (∫ x, move (triple A B C step) x s) ≤ 256^2 * M := by
  simp only [move,triple_diff]
  have ht := triple_test A B C (window_test s)
  refine ⟨ht.sq_int (triple_int A B C (window_test s) (window_int hs)),?_⟩
  have h2 : 2/J ≤ 2 := div_le_self (by norm_num) hj
  apply spectral_bound ht (triple_support ha hb hc hs (hs'.trans h2))
  intro N
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm N) (sq_nonneg 256))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  rw [triple_transform A B C hs]
  simp only [norm_mul,mul_pow]
  have h := pow_le_pow_left₀ (norm_nonneg _) (arc_bound hj hs hs' n) 2
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  unfold cost
  rw [div_pow]
  ring

theorem moving_spectral {A B C : Axis} {T H M : ℝ} (ha : Narrow A) (hb : Narrow B)
    (hc : Narrow C) (ht : 0 < T) (hh : 0 < H) (hht : H ≤ T)
    (hm : ∀ N, (∑ n ∈ Finset.range N, cost A B C (T/H) n) ≤ M) :
    energy T (fun t => triple A B C step (Real.log (t+H)) -
      triple A B C step (Real.log t)) ≤ 96 * (256^2 * M) := by
  apply moving_bound (triple_test A B C step_test) ht hh hht
  intro s hs
  apply triple_spectral ha hb hc ((one_le_div hh).mpr hht) hs.1.le _ hm
  rw [div_div_eq_mul_div,mul_div_assoc]
  exact hs.2

end Chan.Cubic
