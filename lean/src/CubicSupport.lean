import CubicThird
import CubicParseval

/-! A common interval for the three translated log axes. -/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic
open Block

structure Narrow (A : Axis) : Prop where
  lo : 0 ≤ A.lo
  loc : ∃ c : ℝ, ∀ x ∈ Ioc A.lo A.hi, |A.loc x - c| ≤ 30

theorem narrow_log {a b j : ℝ} (ha : 0 < a) (hb : b ≤ 256*a) (hj : |j| ≤ 2) (c : ℝ) :
    Narrow (logAxis a b j c) := by
  refine ⟨ha.le,j * Real.log a + c,?_⟩
  intro x hx
  change |j*Real.log x + c - (j*Real.log a + c)| ≤ 30
  change x ∈ Ioc a b at hx
  have he : Real.log 256 ≤ 8 := by
    rw [show (256:ℝ) = 2^8 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hx' := ha.trans hx.1
  rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg
    (sub_nonneg.mpr (Real.log_le_log ha hx.1.le))]
  have h : Real.log x - Real.log a ≤ 8 := by
    have hl := Real.log_le_log hx' (hx.2.trans hb)
    rw [Real.log_mul (by norm_num) ha.ne'] at hl
    linarith
  exact (mul_le_mul hj h (sub_nonneg.mpr (Real.log_le_log ha hx.1.le)) (by norm_num)).trans
    (by norm_num)

private lemma translation_zero {f : ℝ → ℝ} {c x y d u : ℝ}
    (hf : ∀ z, d < |z-c| → f z = 0)
    (hx : d+30 < |x-(c+y)|) (hu : |u-y| ≤ 30) : f (x + -u) = 0 := by
  apply hf
  by_contra! h
  have he : x-(c+y) = (x + -u-c) + (u-y) := by ring
  rw [he] at hx
  exact (not_le.mpr hx) ((abs_add_le _ _).trans (add_le_add h hu))

lemma Narrow.shift {A : Axis} {f : ℝ → ℝ} {d : ℝ} (ha : Narrow A) (hf : Confined f d) :
    Confined (A.rev.op f) (d+30) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨y,hy⟩ := ha.loc
  refine ⟨c+y,fun x hx => ?_⟩
  have he : EqOn (fun u => f (x + -A.loc u)) (fun _ => (0:ℝ)) (Ioc A.lo A.hi) :=
    fun _ hu => translation_zero hc hx (hy _ hu)
  exact (D_congr ha.lo he).trans (by simp [D])

lemma Narrow.discrete {A : Axis} {f : ℝ → ℝ} {d : ℝ} (ha : Narrow A) (hf : Confined f d) :
    Confined (Cubic.discrete A f) (d+30) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨y,hy⟩ := ha.loc
  refine ⟨c+y,fun x hx => Finset.sum_eq_zero fun n hn => ?_⟩
  have hi := Finset.mem_Ioc.mp hn
  have hn0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hi.1)
  exact translation_zero hc hx (hy _
    ⟨(Nat.floor_lt ha.lo).mp hi.1,(Nat.le_floor_iff' hn0).mp hi.2⟩)

lemma window_support {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2) :
    Confined (window s) 10 := by
  refine ⟨0,?_⟩
  intro x hx
  simp only [window,step,indicator_apply,mem_Ici,sub_zero] at *
  rcases lt_abs.mp hx with h|h
  · rw [ite_eq_left (by linarith : 0 ≤ x+s),ite_eq_left (by linarith : 0 ≤ x),sub_self]
  · rw [ite_eq_right (by linarith : ¬ 0 ≤ x+s),ite_eq_right (by linarith : ¬ 0 ≤ x),sub_self]

theorem triple_support {A B C : Axis} (ha : Narrow A) (hb : Narrow B) (hc : Narrow C)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2) :
    Confined (triple A B C (window s)) 100 := by
  have h := hc.discrete (ha.shift (hb.shift (window_support hs hs')))
  norm_num at h
  exact h

end Chan.Cubic
