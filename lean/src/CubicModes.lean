import CubicRay
import CubicHarmonic
import CubicLow

/-! # Integral estimates at each integer frequency -/

noncomputable section
open Set Chan.Transition
open scoped Real
namespace Chan.Cubic.Osc

def saddle (a b : ℝ) (f p q : ℝ → ℝ) (k : ℤ) :=
  let z := root a b p k
  exponential (f z - k*z + 1/8) / (Real.sqrt (q z) : ℂ)

def ends (K lam u v : ℝ) (k : ℤ) : ℝ :=
  6*K*(1+width lam) * (loss u k + loss v k)

variable {a b L lam K R z : ℝ} {f p q : ℝ → ℝ} {k : ℤ}
variable (h : Curved a b L lam K f p q)
include h

private lemma first_on {u v d : ℝ} (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v)
    (hd : 0 < d) (hg : ∀ x ∈ Icc u v, d ≤ |p x-k|) :
    ‖mode u v f k‖ ≤ 4/d := by
  have hi := Icc_subset_Icc hu hv
  exact first_derivative (p := fun x => p x-k) (q := q) huv
    (fun x hx => shift_deriv h.deriv k x (hi hx))
    (fun x hx => (h.deriv2 x (hi hx)).sub_const _) (fun x hx =>
      h.hlam.le.trans (h.lower x (hi hx))) hd hg

private lemma outer_mode {d : ℝ} (hd : 0 ≤ d)
    (hg : ∀ x ∈ Icc a b, d ≤ |p x-k|)
    (hc : ∀ x ∈ Icc (a+width lam) (b-width lam), lam*width lam ≤ |p x-k|) :
    ‖mode a b f k‖ ≤ 6*K*(1+width lam) * (1+d)⁻¹ := by
  have hs := width_pos h.hlam
  have hl := h.hlam
  have hk := h.hK
  have hh : d*‖mode a b f k‖ ≤ 4 := by
    rcases hd.eq_or_lt with rfl | hd'
    · norm_num
    rw [mul_comm]
    exact (le_div_iff₀ hd').mp (first_on h le_rfl le_rfl h.hab hd' hg)
  have htriv (u v : ℝ) (huv : u ≤ v) : ‖mode u v f k‖ ≤ v-u :=
    phase_trivial _ huv
  have h6 : ‖mode a b f k‖ ≤ 6*width lam := by
    by_cases he : a + width lam ≤ b - width lam
    · have ha : a ≤ a + width lam := by linarith
      have hb : b - width lam ≤ b := by linarith
      have hm := first_on h ha hb he (mul_pos hl hs) hc
      rw [show 4/(lam*width lam) = 4*(1/(lam*width lam)) by ring, inv_width hl] at hm
      have hi (u v : ℝ) (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) :=
        phase_int (p := fun x => p x - k) huv
          (fun x hx => shift_deriv h.deriv k x (Icc_subset_Icc hu hv hx))
      have h1 := hi _ _ le_rfl (he.trans hb) ha
      have h2 := hi _ _ ha hb he
      have h3 := hi _ _ (ha.trans he) le_rfl hb
      have hsum : mode a b f k = mode a (a+width lam) f k +
          mode (a+width lam) (b-width lam) f k + mode (b-width lam) b f k := by
        unfold mode
        rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
          intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
      rw [hsum]
      refine (norm_add_le ..).trans ((add_le_add
        ((norm_add_le ..).trans (add_le_add (htriv _ _ ha) hm)) (htriv _ _ hb)).trans ?_)
      linarith
    exact (htriv _ _ h.hab).trans (by linarith)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith only [hh,h6,hk,mul_le_mul_of_nonneg_right hk hs.le]

lemma inactive (hk : k ∉ Finset.Ioc ⌊p a⌋ ⌊p b⌋) :
    ‖mode a b f k‖ ≤ ends K lam (p a) (p b) k := by
  have ha := left_mem_Icc.mpr h.hab
  have hb := right_mem_Icc.mpr h.hab
  have hl := h.hlam
  have hs := width_pos hl
  have hi : Icc (a+width lam) (b-width lam) ⊆ Icc a b := Icc_subset_Icc
    (by linarith) (by linarith)
  have hK := h.hK
  have hp : 0 ≤ 6*K*(1+width lam) := by positivity
  by_cases he : k ≤ ⌊p a⌋
  · have hd := Int.le_floor.mp he
    unfold ends
    refine le_trans (b := 6*K*(1+width lam) * loss (p a) k) ?_
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (loss_pos _ _).le) hp)
    apply outer_mode h (abs_nonneg _)
    · intro t ht
      rw [abs_of_nonneg (sub_nonneg.mpr hd)]
      exact (sub_le_sub (h.strict.monotoneOn ha ht ht.1) le_rfl).trans (le_abs_self _)
    intro t ht
    have hg := (h.secant ha (hi ht) (hi ht).1).1
    have hh := mul_le_mul_of_nonneg_left (show width lam ≤ t-a by linarith [ht.1]) hl.le
    exact le_trans (by linarith only [hg,hd,hh]) (le_abs_self (p t-k))
  have hd := Int.floor_lt.mp (show ⌊p b⌋ < k by
    rw [Finset.mem_Ioc] at hk
    omega)
  unfold ends
  refine le_trans (b := 6*K*(1+width lam) * loss (p b) k) ?_
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (loss_pos _ _).le) hp)
  apply outer_mode h (abs_nonneg _)
  · intro t ht
    rw [abs_of_nonpos (sub_nonpos.mpr hd.le)]
    exact le_trans (by linarith only [h.strict.monotoneOn ht hb ht.2]) (neg_le_abs (p t-k))
  intro t ht
  have hg := (h.secant (hi ht) hb (hi ht).2).1
  have hh := mul_le_mul_of_nonneg_left (show width lam ≤ b-t by linarith [ht.2]) hl.le
  exact le_trans (by linarith only [hg,hd,hh]) (neg_le_abs (p t-k))

private lemma along_ray (hz : p z = k) {d s : ℝ} (hd : 0 ≤ d) (hdL : d ≤ K*L)
    (hs : |s| = 1) (hmap : ∀ t ∈ Icc 0 d, z+s*t ∈ Icc a b)
    (hR : 2 ≤ R) (hdR : d ≤ R) (hlR : lam ≤ R) :
    ‖(∫ t in (0:ℝ)..d, exponential (f (z+s*t) - k*(z+s*t))) -
      exponential (f z - k*z) * half (q z)‖ ≤
      2*K*(1+width lam) * loss (p (z+s*d)) k + bulk K R lam L := by
  let g (t : ℝ) := z+s*t
  let F (x : ℝ) := f x-k*x
  let P (t : ℝ) := (p (g t)-k)*s
  have hg (t : ℝ) : HasDerivAt g s t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul s).const_add z)
  have h0 : g 0 = z := by simp [g]
  have hsq : s^2 = 1 := by rw [← sq_abs, hs, one_pow]
  have hh : Ray d L lam K (fun t => F (g t) - F z) P (fun t => q (g t)) := by
    refine ⟨⟨hd,h.hL,h.hlam,h.hK,by simpa,h.scale,?_,?_,?_,?_,?_⟩,?_,?_⟩
    · intro t ht
      exact ((shift_deriv h.deriv k _ (hmap t ht)).comp t (hg t)).sub_const _
    · intro t ht
      have he := (((h.deriv2 _ (hmap t ht)).comp t (hg t)).sub_const (k:ℝ)).mul_const s
      rw [mul_assoc, ← sq, hsq, mul_one] at he
      exact he
    · exact fun t ht => h.lower _ (hmap t ht)
    · exact fun t ht => h.upper _ (hmap t ht)
    · intro u hu v hv
      have he := h.lip _ (hmap u hu) _ (hmap v hv)
      rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, hs, one_mul] at he
      exact he
    · simp [h0]
    simp [P, h0, hz]
  have he := hh.estimate hR hdR hlR
  rw [h0, show |P d| = |p (z+s*d) - k| by unfold P g; rw [abs_mul,hs,mul_one]] at he
  have hfac : (∫ t in (0:ℝ)..d, exponential (f (z+s*t) - k*(z+s*t))) =
      exponential (F z) * ∫ t in (0:ℝ)..d, exponential (F (g t) - F z) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← exp_add, show F z + (F (g t) - F z) = F (g t) by ring]
  rw [hfac]
  change ‖exponential (F z) * _ - exponential (F z) * _‖ ≤ _
  rw [← mul_sub, norm_mul, Fresnel.phase_norm, one_mul, loss, ← div_eq_mul_inv]
  exact he

lemma active (hk : k ∈ Finset.Ioc ⌊p a⌋ ⌊p b⌋) (hR : 2 ≤ R) (hlen : b-a ≤ R)
    (hlR : lam ≤ R) :
    ‖mode a b f k - saddle a b f p q k‖ ≤ ends K lam (p a) (p b) k + 2*bulk K R lam L := by
  obtain ⟨hz,hk'⟩ := root_spec h hk
  let z := root a b p k
  have ha : a ≤ z := hz.1.le
  have hb : z ≤ b := hz.2
  have hl := h.length
  have hleft := along_ray h (z := z) hk' (s := -1) (sub_nonneg.mpr ha) (by linarith)
    (by norm_num) (fun t ht => by constructor <;> linarith [ht.1,ht.2]) hR (by linarith) hlR
  have hright := along_ray h (z := z) hk' (s := 1) (sub_nonneg.mpr hb) (by linarith)
    (by norm_num) (fun t ht => by constructor <;> linarith [ht.1,ht.2]) hR (by linarith) hlR
  let G (t : ℝ) := exponential (f t - k*t)
  have el := intervalIntegral.integral_comp_sub_left (a := 0) (b := z-a) G z
  have er := intervalIntegral.integral_comp_add_left (a := 0) (b := b-z) G z
  simp only [neg_one_mul, ← sub_eq_add_neg, sub_sub_cancel] at hleft
  simp only [one_mul, show z + (b-z) = b by ring] at hright
  simp only [sub_sub_cancel, sub_zero] at el
  simp only [add_zero, show z + (b-z) = b by ring] at er
  unfold G at el er
  rw [el] at hleft
  rw [er] at hright
  have hi := phase_int h.hab (p := fun t => p t-k) (shift_deriv h.deriv k)
  have he : mode a b f k = mode a z f k + mode z b f k := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (by rw [uIcc_of_le ha, uIcc_of_le h.hab]; exact Icc_subset_Icc le_rfl hb))
      (hi.mono_set (by rw [uIcc_of_le hb, uIcc_of_le h.hab]; exact Icc_subset_Icc ha le_rfl))).symm
  let W := exponential (f z - k*z) * half (q z)
  have hs : saddle a b f p q k = W + W := by
    unfold saddle W half
    dsimp only [z]
    rw [exp_add]
    ring
  rw [he, hs, add_sub_add_comm]
  refine (norm_add_le ..).trans ((add_le_add hleft hright).trans ?_)
  have hp := mul_nonneg (show 0 ≤ K*(1+width lam) from
    mul_nonneg (zero_le_one.trans h.hK) (by have := width_pos h.hlam; positivity))
    (add_nonneg (loss_pos (p a) k).le (loss_pos (p b) k).le)
  unfold ends
  linarith only [hp]

end Chan.Cubic.Osc
