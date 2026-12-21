import CubicThird
import CubicCount
import ChanBlock

/-!
# Recovering the discrete cube-full window

The count coordinate carries the first subtraction. The four-power coordinate
carries the continuous second density. The five-power coordinate is discrete.
-/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic
open Block

def fourAxis (B h : ℝ) : Axis :=
  logAxis (B/h) (2*(B/h)) (4/3) ((4/3)*Real.log h)

def fiveAxis (D k : ℝ) : Axis :=
  logAxis (D/k) (2*(D/k)) (5/3) ((5/3)*Real.log k)

def row (H B D h k t : ℝ) : ℝ :=
  ∑ n ∈ lattice (D/k) (2*(D/k)), Chan.D (B/h) (2*(B/h)) fun x =>
    diff H (period (h*x) (k*n)) t

def cumulative (T B D h k : ℝ) : ℝ → ℝ :=
  triple (fourAxis B h) (countAxis (T/period B D)) (fiveAxis D k) step

lemma in_lattice {a b : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ∈ lattice a b) :
    (n:ℝ) ∈ Ioc a b := by
  obtain ⟨hl,hh⟩ := Finset.mem_Ioc.mp hn
  exact ⟨(Nat.floor_lt ha).mp hl,
    (Nat.le_floor_iff' (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hl))).mp hh⟩

lemma scale_lattice {B h x : ℝ} (hh : 0 < h) (hx : x ∈ Ioc (B/h) (2*(B/h))) :
    h*x ∈ Ioc B (2*B) := by
  rw [mul_comm h x]
  refine ⟨(div_lt_iff₀ hh).mp hx.1, (le_div_iff₀ hh).mp ?_⟩
  rw [mul_div_assoc]
  exact hx.2

lemma period_double {B D : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D) :
    period (2*B) (2*D) = 8 * period B D := by
  apply (Odd.strictMono_pow (by decide : Odd 3)).injective
  dsimp only
  rw [period_cube (by positivity) (by positivity),mul_pow 8,period_cube hb hd]
  ring

private lemma on_window {t H h k x y v : ℝ} (ht : 0 < t) (hh : 0 < H)
    (hh' : 0 < h) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hv : 0 < v) :
    window (Real.log (t+H) - Real.log t)
      (Real.log t + -((5/3)*Real.log y + (5/3)*Real.log k) +
        -((4/3)*Real.log x + (4/3)*Real.log h) + -(1*Real.log v + 0)) =
    (Ioc (t / period (h*x) (k*y)) ((t+H) / period (h*x) (k*y))).indicator
      (fun _ => (1:ℝ)) v := by
  have hp := period_pos (mul_pos hh' hx) (mul_pos hk hy)
  have he (u : ℝ) (hu : 0 < u) :
      Real.log u + -((5/3)*Real.log y + (5/3)*Real.log k) +
        -((4/3)*Real.log x + (4/3)*Real.log h) = Real.log (u / period (h*x) (k*y)) := by
    rw [Real.log_div hu.ne' hp.ne',period,Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity),Real.log_rpow (by positivity),
      Real.log_mul hh'.ne' hx.ne',Real.log_mul hk.ne' hy.ne']
    ring
  have hs := sub_nonneg.mpr (Real.log_le_log ht (le_add_of_nonneg_right hh.le))
  rw [window_eq hs,one_mul,add_zero]
  have he' : Real.log t + -((5/3)*Real.log y + (5/3)*Real.log k) +
      -((4/3)*Real.log x + (4/3)*Real.log h) + (Real.log (t+H) - Real.log t) =
      Real.log ((t+H) / period (h*x) (k*y)) := by
    rw [← he _ (by positivity)]
    ring
  rw [he',he t ht]
  simp only [indicator_apply,mem_Ioc,Real.log_lt_log_iff (div_pos ht hp) hv,
    Real.log_le_log_iff hv (div_pos (add_pos ht hh) hp)]

lemma recover_row {T H B D h k t : ℝ} (ht : 0 < T) (hh : 0 < H) (hht : H ≤ T)
    (hb : 0 < B) (hd : 0 < D) (hu : 0 < h) (hv : 0 < k)
    (hi : t ∈ Ioc T (T*Real.sqrt 2)) :
    cumulative T B D h k (Real.log (t+H)) - cumulative T B D h k (Real.log t) =
      row H B D h k t := by
  let A := T / period B D
  have hp := period_pos hb hd
  have ha : 0 < A := div_pos ht hp
  have ht' := ht.trans hi.1
  have ht2 : t ≤ 2*T := by
    linarith [hi.2,mul_le_mul_of_nonneg_left sqrt_two_le ht.le]
  have he := triple_diff (fourAxis B h) (countAxis A) (fiveAxis D k)
    (Real.log (t+H) - Real.log t) (Real.log t)
  rw [add_sub_cancel] at he
  refine he.trans ?_
  simp only [triple,discrete,row,fiveAxis,fourAxis,countAxis,logAxis,Axis.op,Axis.rev]
  apply Finset.sum_congr rfl
  intro n hn
  have hy := in_lattice (show 0 ≤ D/k by positivity) hn
  have hy' := (show 0 < D/k by positivity).trans hy.1
  have hny := scale_lattice hv hy
  apply D_congr (show 0 ≤ B/h by positivity)
  intro x hx
  have hx' := (show 0 < B/h by positivity).trans hx.1
  have hnx := scale_lattice hu hx
  let p := period (h*x) (k*n)
  have hmin : period B D ≤ p := period_mono hb.le hd.le hnx.1.le hny.1.le
  have hmax : p ≤ 8 * period B D :=
    (period_mono (by positivity) (by positivity) hnx.2 hny.2).trans_eq (period_double hb.le hd.le)
  have hp' := hp.trans_le hmin
  have hlo : A/16 ≤ t/p := by
    rw [le_div_iff₀ hp']
    refine (mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ A/16)).trans ?_
    rw [show A/16 * (8*period B D) = T/2 by unfold A; field_simp; norm_num]
    linarith [hi.1]
  have hhi : (t+H)/p ≤ 16*A := by
    refine (div_le_div₀ (by positivity) (by linarith : t+H ≤ 16*T) hp hmin).trans_eq ?_
    unfold A
    ring
  have hmid : t/p ≤ (t+H)/p := div_le_div_of_nonneg_right (by linarith) hp'.le
  refine Eq.trans ?_ (D_interval (show 0 ≤ A/16 by positivity) hlo hmid hhi)
  apply D_congr (show 0 ≤ A/16 by positivity)
  intro v hi'
  exact on_window ht' hh hu hv hx' hy' ((show 0 < A/16 by positivity).trans hi'.1)

end Chan.Cubic
