import CubicLocalPoint

/-! # Summing the weighted stationary errors over the shift -/

noncomputable section
open Set Chan.Transition
namespace Chan.Cubic.LogDiff

def exactWave (P : ℝ) (U : ℕ) (ξ θ L a b : ℝ) (n : ℕ) :=
  ∑ h ∈ rows P U L a b, exponential (θ*h) *
    main (cap P U) (smoothWidth U) ξ a b h (ξ*n) / (L:ℂ)

def rowCost (P C : ℝ) := C * (2*P^2) * (1+Real.log (6*P^4))

lemma inv_sum (N : ℕ) :
    ∑ h ∈ Finset.Icc 1 N, 1 / Real.sqrt h ≤ 2*Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have he : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext
      simp only [Finset.mem_insert,Finset.mem_Icc]
      omega
    rw [he, Finset.sum_insert (by simp), Nat.cast_succ]
    have h1 : 0 < Real.sqrt (n+1:ℝ) := by positivity
    have h3 : 1 / Real.sqrt (n+1:ℝ) ≤ 2*Real.sqrt (n+1:ℝ)-2*Real.sqrt n := by
      rw [div_le_iff₀ h1]
      nlinarith only [Real.sq_sqrt (by positivity : (0:ℝ) ≤ n+1),
        Real.sq_sqrt (Nat.cast_nonneg n),sq_nonneg (Real.sqrt (n+1:ℝ)-Real.sqrt n)]
    linarith

variable {P ξ L a b t u C : ℝ} {U h n : ℕ}

namespace Box
variable (H : Box P U ξ L a b)
include H

lemma log_factor : 0 < 1+Real.log (6*P^4) := by
  have hh := one_le_pow₀ (n := 4) H.p1
  exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by linarith))

lemma rowCost_pos (hC : 0 < C) : 0 < rowCost P C := by
  have := H.log_factor
  have := H.ppos
  unfold rowCost
  positivity

private lemma log_bound (ht : times P U t) (hh : h ∈ rows P U L a b)
    (hu : u ∈ Icc a (b-h)) :
    1+Real.log (2+|slope t h u|+|slope t h (b-h)|+curvature P U L h+L) ≤
      (1+Real.log (6*P^4))*(1+Real.log U) := by
  have hp := H.ppos
  have hl := H.lpos
  have ht0 := H.tpos ht
  have hu0 := H.upos
  have hL := H.hL
  have hh' : (h:ℝ) ≤ P*L := by linarith [(row_mem hh).2.1,H.hi,H.apos]
  have hpow := one_le_pow₀ (n := 4) H.p1
  have hU := le_mul_of_one_le_left hu0.le hpow
  have hs (x : ℝ) (hx : x ∈ Icc a (b-h)) : |slope t h x| ≤ P^4*U := by
    have hx0 := H.apos.trans_le hx.1
    have hs0 : 0 ≤ speed t h x := by unfold speed; positivity
    rw [slope, abs_neg, abs_of_nonneg hs0]
    calc
      _ ≤ P^3*U*h/L^2 := (H.speeds ht hx).2
      _ ≤ P^3*U*(P*L)/L^2 := by gcongr
      _ = P^4*U/L := by field_simp
      _ ≤ _ := div_le_self (by positivity) hL
  have hcu : curvature P U L h ≤ P^4*U := by
    unfold curvature
    calc
      _ ≤ U*(P*L)/(P^4*L^3) := by gcongr
      _ = U/(P^3*L^2) := by field_simp
      _ ≤ U := div_le_self (by positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ H.p1) (one_le_pow₀ hL))
      _ ≤ _ := hU
  have hc : 0 ≤ curvature P U L h := by unfold curvature; positivity
  have hh1 := hs _ (right_mem_Icc.mpr (row_mem hh).2.1)
  have hb : 2+|slope t h u|+|slope t h (b-h)|+curvature P U L h+L ≤ 6*P^4*U := by
    linarith only [hs _ hu,hh1,hcu,hU,H.lu,H.u1]
  have hlog := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) hu0.ne'] at hlog
  linarith only [hlog,mul_nonneg (Real.log_nonneg (show 1 ≤ 6*P^4 by linarith))
    (Real.log_nonneg H.u1)]

private lemma width_bound (hh : h ∈ rows P U L a b) :
    1 + 1/Real.sqrt (curvature P U L h) ≤ 2*P^2*Real.sqrt L*(1/Real.sqrt h) := by
  have hp := H.ppos
  have hu := H.upos
  have hl := H.lpos
  have hh0 : (0:ℝ) < h := by exact_mod_cast (row_mem hh).1
  have hc : 0 < curvature P U L h := by unfold curvature; positivity
  have hh' : (h:ℝ) ≤ P*L := by linarith [(row_mem hh).2.1,H.hi,H.apos]
  have h1 : 1 ≤ P^2*Real.sqrt L*(1/Real.sqrt h) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul,
      Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt hl.le]
    exact hh'.trans (mul_le_mul_of_nonneg_right
      (by rw [← pow_mul]; exact le_self_pow₀ H.p1 (by decide)) hl.le)
  have h2 : 1/Real.sqrt (curvature P U L h) ≤ P^2*Real.sqrt L*(1/Real.sqrt h) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hl.le]
    unfold curvature
    field_simp
    exact H.scale
  linarith only [h1,h2]

lemma single_row (hC : 0 < C) (hst : Standard (P^12) C)
    (ht : times P U t) (hh : h ∈ rows P U L a b) :
    ‖(∑ i ∈ lattice a (b-h), (triangle (smoothWidth U) ξ h i:ℂ) *
       exponential (phase t h i)) -
      main (cap P U) (smoothWidth U) ξ a b h t‖ ≤
      rowCost P C * (1+Real.log U)*Real.sqrt L * (1/Real.sqrt h) := by
  have hc := H.rowCost_pos hC
  have hu := Real.log_nonneg H.u1
  apply H.weighted_row ht hh (by positivity)
  intro u hu'
  have hs := (H.curved ht hh).subinterval hu'.1 hu'.2 le_rfl
  refine (hst _ _ _ _ _ _ _ hs).trans ?_
  have hf := H.log_factor
  have hw := H.width_bound hh
  have hg := H.log_bound ht hh hu'
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hw hC.le) hg
    (by
      have := hs.hlam
      have := H.hL
      exact add_nonneg zero_le_one (Real.log_nonneg
        (by linarith [abs_nonneg (slope t h u),abs_nonneg (slope t h (b-h))])))
    (by positivity)).trans_eq (by unfold rowCost; ring)

lemma discrepancy (hC : 0 < C) (hst : Standard (P^12) C) (θ : ℝ)
    (hn : n ∈ wideBand U) :
    ‖localError U ξ θ L a b n - exactWave P U ξ θ L a b n‖ ≤
      2*P*rowCost P C*(1+Real.log U)/Real.sqrt (smoothWidth U) := by
  have hp := H.ppos
  have hl := H.lpos
  have hg := H.gpos
  have hc := H.rowCost_pos hC
  have hu := Real.log_nonneg H.u1
  let A := rowCost P C * (1+Real.log U)*Real.sqrt L / L
  rw [H.local_rows, exactWave, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans (b := ∑ h ∈ rows P U L a b, A * (1/Real.sqrt h)) ?_ ?_)
  · refine Finset.sum_le_sum fun h hh => ?_
    rw [← sub_div, ← mul_sub, norm_div, norm_mul, exp_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hl.le]
    unfold A
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (H.single_row hC hst (H.time (band_mem H.hu hn).1) hh) hl.le
  rw [← Finset.mul_sum, rows]
  let N := ⌊min (b-a) (P^2*L/smoothWidth U)⌋₊
  have hn' : (N:ℝ) ≤ P^2*L/smoothWidth U :=
    (Nat.floor_le (le_min (sub_nonneg.mpr H.hab) (by positivity))).trans (min_le_right ..)
  have he : Real.sqrt N ≤ P*Real.sqrt L / Real.sqrt (smoothWidth U) := by
    rw [Real.sqrt_le_left (by positivity),div_pow,mul_pow,Real.sq_sqrt hl.le,Real.sq_sqrt hg.le]
    exact hn'
  refine (mul_le_mul_of_nonneg_left ((inv_sum N).trans (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2))) (by unfold A; positivity)).trans_eq ?_
  unfold A
  field_simp
  rw [Real.sq_sqrt hl.le]

end Box
end Chan.Cubic.LogDiff
