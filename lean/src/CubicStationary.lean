import CubicModes

/-! # The finite stationary phase transform -/

noncomputable section
open Set Chan.Transition
open scoped Real ComplexConjugate
namespace Chan.Cubic

lemma Curved.subinterval {a b u v L lam K : ℝ} {f p q : ℝ → ℝ}
    (h : Curved a b L lam K f p q) (ha : a ≤ u) (huv : u ≤ v) (hb : v ≤ b) :
    Curved u v L lam K f p q := by
  have hi := Icc_subset_Icc ha hb
  exact ⟨huv,h.hL,h.hlam,h.hK,by linarith [h.length],h.scale,
    fun t ht => h.deriv t (hi ht), fun t ht => h.deriv2 t (hi ht),
    fun t ht => h.lower t (hi ht), fun t ht => h.upper t (hi ht),
    fun t ht y hy => h.lip t (hi ht) y (hi hy)⟩

lemma Curved.add_linear {a b L lam K : ℝ} {f p q : ℝ → ℝ}
    (h : Curved a b L lam K f p q) (θ : ℝ) :
    Curved a b L lam K (fun t => f t + θ*t) (fun t => p t + θ) q := by
  refine ⟨h.hab,h.hL,h.hlam,h.hK,h.length,h.scale,?_,?_,h.lower,h.upper,h.lip⟩
  · intro t ht
    simpa using! (h.deriv t ht).add ((hasDerivAt_id' t).const_mul θ)
  exact fun t ht => (h.deriv2 t ht).add_const θ

namespace Osc

def transformCost (K : ℝ) := 4*π + 5 + 288*K + 2*(K^2+K)*cost K

variable {a b L lam K R : ℝ} {f p q : ℝ → ℝ} {k : ℤ}

private lemma active_abs (ha : |p a| ≤ R) (hb : |p b| ≤ R)
    (hk : k ∈ Finset.Ioc ⌊p a⌋ ⌊p b⌋) : |(k:ℝ)| ≤ R := by
  obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hk
  exact abs_le.mpr ⟨(abs_le.mp ha).1.trans (Int.floor_lt.mp hl).le,
    (Int.le_floor.mp hr).trans (abs_le.mp hb).2⟩

private lemma remove_weight (hab : a ≤ b) (f : ℝ → ℝ) (hlen : b-a ≤ R)
    (hk : |(k:ℝ)| ≤ R) :
    ‖(wt (cut R) k : ℂ) * mode a b f k - mode a b f k‖ ≤ R^2 / cut R := by
  rw [← sub_one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, wt, sub_right_comm,
    sub_self, zero_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ |(k:ℝ)| / cut R), div_mul_eq_mul_div, sq]
  exact div_le_div_of_nonneg_right (mul_le_mul hk ((phase_trivial _ hab).trans hlen)
    (norm_nonneg _) ((abs_nonneg _).trans hk)) (by positivity)

private lemma endpoint_sum (hR : 2 ≤ R) (hk : 1 ≤ K) (hl : 0 < lam) (ha : |a| ≤ R)
    (hb : |b| ≤ R) :
    ∑ k ∈ freq (cut R), ends K lam a b k ≤ 288*K*(1+width lam)*(1+Real.log R) := by
  have hs := width_pos hl
  unfold ends
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (loss_sum hR ha) (loss_sum hR hb))
    (by positivity)).trans_eq (by ring)

variable (h : Curved a b L lam K f p q)
include h

private lemma bulk_sum (hR : 2 ≤ R) (ha : |p a| ≤ R) (hb : |p b| ≤ R) :
    ((Finset.Ioc ⌊p a⌋ ⌊p b⌋).card : ℝ) * (2*bulk K R lam L + R^2 / cut R) ≤
      2*(K^2+K)*cost K*(1+Real.log R) + 3 := by
  have hk := h.hK
  have hl := h.hlam
  have hL := h.hL
  have hd : 0 < lam*L := by positivity
  have hrc : 0 < R := by linarith
  have hh := Real.log_nonneg (by linarith : 1 ≤ R)
  have hc := cost_pos hk
  have h₁ := left_mem_Icc.mpr h.hab
  have h₂ := right_mem_Icc.mpr h.hab
  have hm := card_floor (h.strict.monotoneOn h₁ h₂ h.hab)
  have hk0 : 0 < K := by linarith
  have hh1 : p b-p a+1 ≤ (K^2+K)*(lam*L) := by
    have hs := (div_le_iff₀ hk0).mp h.scale
    have hp := (h.secant h₁ h₂ h.hab).2.trans
      (mul_le_mul_of_nonneg_left h.length (by positivity))
    linarith only [hp,hs]
  have hh2 : p b-p a+1 ≤ 3*R := by
    linarith only [hR,(abs_le.mp ha).1,(abs_le.mp hb).2]
  rw [mul_add]
  refine add_le_add ?_ ?_
  · unfold bulk
    exact (mul_le_mul_of_nonneg_right (hm.trans hh1) (by positivity)).trans_eq
      (by field_simp)
  refine (mul_le_mul_of_nonneg_right (hm.trans hh2) (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (cut_pos hR))]
  have hcut : R^4 ≤ (cut R:ℝ) := Nat.le_ceil _
  linarith only [hcut, pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : (3:ℕ) ≤ 4)]

private lemma compare_modes (hR : 2 ≤ R) (hlen : b-a ≤ R) (hlR : lam ≤ R)
    (ha : |p a| ≤ R) (hb : |p b| ≤ R) :
    ‖(∑ k ∈ freq (cut R), (wt (cut R) k : ℂ) * mode a b f k) -
      ∑ k ∈ Finset.Ioc ⌊p a⌋ ⌊p b⌋, saddle a b f p q k‖ ≤
      288*K*(1+width lam)*(1+Real.log R) + (2*(K^2+K)*cost K*(1+Real.log R)+3) := by
  let S := Finset.Ioc ⌊p a⌋ ⌊p b⌋
  let T := freq (cut R)
  have he : T.filter (fun k => k ∈ S) = S := by
    ext k
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    intro hk
    have hb' := (active_abs ha hb hk).trans (cut_ge hR)
    have hh : |k| ≤ (cut R:ℤ) := by exact_mod_cast hb'
    exact Finset.mem_Icc.mpr (abs_le.mp hh)
  have hs : ∑ k ∈ S, saddle a b f p q k =
      ∑ k ∈ T, if k ∈ S then saddle a b f p q k else 0 := by
    rw [← Finset.sum_filter, he]
  rw [hs, ← Finset.sum_sub_distrib]
  let E := 2*bulk K R lam L + R^2 / cut R
  refine (norm_sum_le ..).trans (le_trans (b := ∑ k ∈ T,
    (ends K lam (p a) (p b) k + if k ∈ S then E else 0)) ?_ ?_)
  · refine Finset.sum_le_sum fun k hk => ?_
    by_cases hi : k ∈ S
    · rw [ite_eq_left hi, ite_eq_left hi]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (mode a b f k) _).trans ?_
      exact (add_le_add (remove_weight h.hab f hlen (active_abs ha hb hi))
        (active h hi hR hlen hlR)).trans_eq (by unfold E; ring)
    rw [ite_eq_right hi, ite_eq_right hi, add_zero, sub_zero, norm_mul, Complex.norm_real]
    obtain ⟨hw,hw'⟩ := wt_mem (cut_pos hR) hk
    rw [Real.norm_of_nonneg hw]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans (inactive h hi)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul]
  exact add_le_add (endpoint_sum hR h.hK h.hlam ha hb) (bulk_sum h hR ha hb)

lemma transform (hR : 2 ≤ R) (hlen : b-a+1 ≤ R) (hlR : lam ≤ R) (ha : |p a| ≤ R)
    (hb : |p b| ≤ R) :
    ‖(∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, exponential (f n)) -
      ∑ k ∈ Finset.Ioc ⌊p a⌋ ⌊p b⌋, saddle a b f p q k‖ ≤
      transformCost K * (1+width lam) * (1+Real.log R) := by
  have hp (x : ℝ) (hx : x ∈ Icc a b) : |p x| ≤ R :=
    abs_le.mpr ⟨(abs_le.mp ha).1.trans
        (h.strict.monotoneOn (left_mem_Icc.mpr h.hab) hx hx.1),
      (h.strict.monotoneOn hx (right_mem_Icc.mpr h.hab) hx.2).trans (abs_le.mp hb).2⟩
  have he := sample hR h.hab hlen h.deriv hp
  have hm := compare_modes h hR (by linarith) hlR ha hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he hm).trans ?_)
  have hs := width_pos h.hlam
  have hr := Real.log_nonneg (by linarith : 1 ≤ R)
  have hk := h.hK
  have hc := cost_pos hk
  have h1 : 4*π+5 ≤ (4*π+5)*(1+width lam)*(1+Real.log R) :=
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hs.le)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hr))
  have h2 : 2*(K^2+K)*cost K*(1+Real.log R) ≤
      2*(K^2+K)*cost K*(1+width lam)*(1+Real.log R) :=
    mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hs.le)) (by positivity)
  unfold transformCost
  linarith only [h1,h2]

end Osc
open Osc

theorem stationary_transform :
    ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (a b L lam : ℝ) (f p q : ℝ → ℝ),
      Curved a b L lam K f p q → ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖(∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, exponential (s * f n)) -
        ∑ k ∈ Finset.Ioc ⌊p a⌋ ⌊p b⌋,
          (let z := root a b p k
           exponential (s * (f z - k * z + 1 / 8)) / (Real.sqrt (q z) : ℂ))‖ ≤
        C * (1 + 1 / Real.sqrt lam) * (1 + Real.log (2 + |p a| + |p b| + lam + L)) := by
  intro K
  refine ⟨|transformCost K * K|+1, by positivity, ?_⟩
  intro a b L lam f p q h s hs
  let Z := 2 + |p a| + |p b| + lam + L
  have hk := h.hK
  have hl := h.hlam
  have hL := h.hL
  have hz : 2 ≤ Z := by unfold Z; linarith [abs_nonneg (p a),abs_nonneg (p b)]
  have hkr : Z ≤ K*Z := le_mul_of_one_le_left (by linarith) hk
  have hlen : b-a+1 ≤ K*Z := by
    have hh : L+1 ≤ Z := by unfold Z; linarith [abs_nonneg (p a),abs_nonneg (p b)]
    linarith only [h.length,hk,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ K)]
  have he := transform h (hz.trans hkr) hlen
    (le_trans (by unfold Z; linarith [abs_nonneg (p a),abs_nonneg (p b)]) hkr)
    (le_trans (by unfold Z; linarith [abs_nonneg (p b)]) hkr)
    (le_trans (by unfold Z; linarith [abs_nonneg (p a)]) hkr)
  have hlog : 1 + Real.log (K*Z) ≤ K * (1+Real.log Z) := by
    have hk0 : 0 < K := by linarith
    rw [Real.log_mul hk0.ne' (by linarith)]
    nlinarith [Real.log_le_sub_one_of_pos hk0, Real.log_nonneg (by linarith : 1 ≤ Z)]
  have hc : 0 ≤ transformCost K := by
    have := cost_pos hk
    unfold transformCost
    positivity
  have hw := width_pos hl
  have hmain := he.trans (mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ transformCost K * (1+width lam) by positivity))
  have hZ := Real.log_nonneg (by linarith : 1 ≤ Z)
  have hp : transformCost K * (1+width lam) * (K * (1+Real.log Z)) ≤
      (|transformCost K*K|+1) * (1+width lam) * (1+Real.log Z) := by
    rw [show transformCost K * (1+width lam) * (K * (1+Real.log Z)) =
      transformCost K*K * (1+width lam) * (1+Real.log Z) by ring]
    gcongr
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  rcases hs with rfl | rfl
  · simp only [one_mul]
    exact hmain.trans hp
  have hcj (u v : ℝ) : conj (exponential u) / (v : ℂ) =
      conj (exponential u / (v : ℂ)) := by rw [map_div₀, Complex.conj_ofReal]
  simp only [neg_one_mul, exp_neg, hcj, ← map_sum, ← map_sub, Complex.norm_conj]
  exact hmain.trans hp

end Chan.Cubic
