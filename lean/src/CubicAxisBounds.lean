import CubicShortBounds
import CubicAxisRaw

/-!
# Extracting the axis inequalities

The third moment always uses the original length. The quadratic, fourth and
clipped estimates all use the shorter of L and U/L.
-/

noncomputable section
open Finset
namespace Chan.Cubic.Exchange

def DualCover (ξ : ℝ) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ (U : ℕ) (L a b : ℝ), 1 ≤ U → 1 ≤ L → L ≤ U →
    LogBox (1/16) 16 L a b →
    let K := (U : ℝ) / L
    Cover U (B * (1 + Real.log (8 * U))) (levelD ξ L a b)
      (fun θ => level ξ θ K (ξ / 16 * K) (32 * ξ * K))

lemma Pack.mono {U : ℕ} {R K M A : ℝ} {f : ℕ → ℝ} (h : Pack U R K M f)
    (hr : 0 ≤ R) (hma : M ≤ A) : Pack U R K A f := by
  refine ⟨h.second.trans ?_, h.fourth.trans ?_, h.clip.trans ?_⟩ <;> gcongr

lemma constant_axis {U : ℕ} {R L B : ℝ} {f : ℕ → ℝ}
    (hu : 1 ≤ U) (hur : (U : ℝ) ≤ R) (hl : 0 < L) (hB : 1 ≤ B)
    (hf : ∀ n, 0 ≤ f n) (h : ∀ n ∈ band U, f n ≤ B) :
    AxisBounds U R L (4 * B ^ 6) f := by
  have hr := (small_le hu).trans hur
  have hR := zero_lt_one.trans_le hr
  have hb := zero_lt_one.trans_le hB
  have hpow (p : ℕ) (hp : p ≤ 6) : (∑ n ∈ band U, f n ^ p) ≤ B ^ 6 * U := by
    calc
      _ ≤ ∑ _ ∈ band U, B ^ 6 := sum_le_sum fun n hn =>
        (pow_le_pow_left₀ (hf _) (h _ hn) p).trans (pow_le_pow_right₀ hB hp)
      _ = _ := by rw [sum_const, band_card, nsmul_eq_mul, mul_comm]
  have hc : B ^ 6 * U ≤ B ^ 6 * R := mul_le_mul_of_nonneg_left hur (by positivity)
  have hmul : B ^ 6 ≤ 4 * B ^ 6 := le_mul_of_one_le_left (by positivity) (by norm_num)
  have hcost (N : ℝ) (hn : 1/2 ≤ N) : basicCost (band U) R N (4 * B ^ 6) f := by
    refine ⟨(hpow 2 (by decide)).trans (hc.trans (by gcongr)), ?_, ?_⟩
    · refine (hpow 4 (by decide)).trans (hc.trans ?_)
      exact (mul_le_mul_of_nonneg_right hmul hR.le).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr (by norm_num)))
    · refine le_trans (sum_le_sum fun n _ => min_le_right (R * f n ^ 2) (f n ^ 6))
        ((hpow 6 le_rfl).trans (hc.trans ?_))
      rw [show 4 * B ^ 6 * R * N ^ 2 = B ^ 6 * R * (4 * N ^ 2) by ring]
      exact le_mul_of_one_le_right (by positivity) (by nlinarith)
  refine ⟨(hpow 2 (by decide)).trans (by gcongr), fun N hn _ => hcost N hn,
    fun hLR => hcost _ (le_trans (by norm_num : (1:ℝ)/2 ≤ 1) ((one_le_div hl).mpr hLR)),
    fun N _ _ => ?_, fun _ n hn => ?_⟩
  · exact (hpow 3 (by decide)).trans (hc.trans
      ((mul_le_mul_of_nonneg_right hmul hR.le).trans
        (le_mul_of_one_le_right (by positivity) (le_max_left _ _))))
  · exact (h n hn).trans ((by simpa using pow_le_pow_right₀ hB (by decide : 1 ≤ 6) :
      B ≤ B ^ 6).trans hmul)

private lemma dual_short {U : ℕ} {L : ℝ} (_hu : 1 ≤ U) (hL : 0 < L)
    (hl : Real.sqrt U ≤ L) : (U : ℝ) / L ≤ Real.sqrt U := by
  rw [div_le_iff₀ hL]
  exact (Real.mul_self_sqrt (by positivity : 0 ≤ (U : ℝ))).ge.trans
    (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _))

lemma short_scales {ξ : ℝ} (hξ : 0 < ξ) (hs : ξ ≤ 1/128) :
    3 * ξ * Real.log (16 / (1/16)) ≤ 1/4 ∧
    3 * ξ * Real.log ((32 * ξ) / (ξ/16)) ≤ 1/4 := by
  have hh : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans
    (by norm_num)
  rw [show (16:ℝ) / (1/16) = 2 ^ 8 by norm_num,
    show 32 * ξ / (ξ/16) = 2 ^ 9 by field_simp; norm_num,
    Real.log_pow, Real.log_pow]
  push_cast
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hh hξ.le, hs]

/-- All inputs from fixed twists, with one common constant. -/
theorem fixed_inputs (h8 : ShortEighth) {ξ ε : ℝ} (hξ : 0 < ξ) (hs : ξ ≤ 1/128)
    (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (U : ℕ) (R L a b : ℝ), 1 ≤ U → (U : ℝ) ≤ R → 1 ≤ L →
      L ≤ U → LogBox (1/16) 16 L a b →
      let M := A * R ^ ε
      let K := (U : ℝ) / L
      (∀ θ, (∑ n ∈ band U, level ξ θ L a b n ^ 3) ≤ M * ((U : ℝ) + L ^ 3)) ∧
      (L ≤ Real.sqrt U → ∀ θ, Pack U R L M (level ξ θ L a b)) ∧
      (Real.sqrt U ≤ L → ∀ θ, Pack U R K M (level ξ θ K (ξ / 16 * K) (32 * ξ * K))) := by
  obtain ⟨h₁, h₂⟩ := short_scales hξ hs
  have hc : (0 : ℝ) < 1/16 := by norm_num
  have hC : (1 : ℝ)/16 ≤ 16 := by norm_num
  have hc' : 0 < ξ / 16 := by positivity
  have hC' : ξ / 16 ≤ 32 * ξ := by linarith
  obtain ⟨A, hA, ha⟩ := dir_moment hc hC hξ h₁ he
  obtain ⟨B, hB, hb⟩ := short_bounds h8 hc hC hξ h₁ he
  obtain ⟨D, hD, hd⟩ := short_bounds h8 hc' hC' hξ h₂ he
  refine ⟨A + B + D, by linarith, ?_⟩
  intro U R L a b hu hur hL hl box
  have hr := (Nat.cast_nonneg U).trans hur
  have hm {T : ℝ} (ht : T ≤ A + B + D) : T * R ^ ε ≤ (A + B + D) * R ^ ε :=
    mul_le_mul_of_nonneg_right ht (by positivity)
  refine ⟨fun θ => ?_, fun h θ => ?_, fun h θ => ?_⟩
  · exact (ha U R L a b θ hu hur hL (hl.trans hur) box 3 (Or.inr rfl)).trans
      (mul_le_mul_of_nonneg_right (hm (by linarith)) (by positivity))
  · exact (hb U R L a b hu hur hL h box θ).mono hr (hm (by linarith))
  · have hk := (one_le_div box.scale).mpr hl
    have hk' := zero_lt_one.trans_le hk
    have hbox : LogBox (ξ / 16) (32 * ξ) (U / L) (ξ / 16 * (U / L)) (32 * ξ * (U / L)) :=
      ⟨hk', le_rfl, mul_le_mul_of_nonneg_right hC' hk'.le, le_rfl⟩
    exact (hd U R _ _ _ hu hur hk (dual_short hu box.scale h) hbox θ).mono hr (hm (by linarith))

lemma middle_axis {U : ℕ} {R L a b ξ D M : ℝ} (hu : 1 ≤ U) (hur : (U : ℝ) ≤ R)
    (hL : 1 ≤ L) (hl : L < U) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (hraw : Cover U D (levelD ξ L a b) (fun θ => level ξ θ L a b))
    (hdual : let K := (U : ℝ) / L
             Cover U D (levelD ξ L a b) (fun θ => level ξ θ K (ξ / 16 * K) (32 * ξ * K)))
    (h₃ : ∀ θ, (∑ n ∈ band U, level ξ θ L a b n ^ 3) ≤ M * ((U : ℝ) + L ^ 3))
    (h₁ : L ≤ Real.sqrt U → ∀ θ, Pack U R L M (level ξ θ L a b))
    (h₂ : Real.sqrt U ≤ L → ∀ θ, let K := (U : ℝ) / L
        Pack U R K M (level ξ θ K (ξ / 16 * K) (32 * ξ * K))) :
    AxisBounds U R L (2 * ((4 * D) ^ 12 * M)) (levelD ξ L a b) := by
  have hp := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le ((small_le hu).trans hur)
  let W := (4 * D) ^ 12 * M
  have hw : 0 < W := by unfold W; positivity
  have ex : ∃ K : ℝ, 1 ≤ K ∧ K ≤ L ∧ K ≤ R / L ∧ Pack U R K W (levelD ξ L a b) := by
    rcases le_total L (Real.sqrt U) with h | h
    · have hsq := (Real.le_sqrt hp.le (by positivity)).mp h
      refine ⟨L, hL, le_rfl, (le_div_iff₀ hp).mpr ?_, hraw.pack hD hM hu hur hL (h₁ h)⟩
      rw [← sq]
      exact hsq.trans hur
    · have hk := (one_le_div hp).mpr hl.le
      exact ⟨U / L, hk, (dual_short hu hp h).trans h, div_le_div_of_nonneg_right hur hp.le,
        hdual.pack hD hM hu hur hk (h₂ h)⟩
  obtain ⟨K, hk, hkL, hkR, hb⟩ := ex
  have hb' := hb.mono hr.le (show W ≤ 2 * W by linarith)
  exact ⟨hb'.second, fun _ _ hn => hb'.basic hur (by positivity) (zero_le_one.trans hk) (hkL.trans hn),
    fun _ => hb'.basic hur (by positivity) (zero_le_one.trans hk) hkR,
    fun _ _ hn => hraw.third hD hM hur hr hp h₃ hn,
    fun h => False.elim ((hl.trans_le hur).not_ge h)⟩

end Chan.Cubic.Exchange

namespace Chan.Cubic.Exchange

private lemma log_absorb {U : ℕ} {R ε : ℝ} (hu : 1 ≤ U) (hur : (U : ℝ) ≤ R)
    (he : 0 < ε) :
    1 + Real.log (8 * U) ≤ (8 + 1 / ε) * R ^ ε := by
  have hu' := small_le hu
  have hu0 := zero_lt_one.trans_le hu'
  rw [Real.log_mul (by norm_num) hu0.ne', add_mul, one_div_mul_eq_div]
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)
  have h := (Real.log_le_rpow_div hu0.le he).trans
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow hu0.le hur he.le) he.le)
  linarith only [hlog, h, Real.one_le_rpow (hu'.trans hur) he.le]

private lemma factor_losses (D A t : ℝ) :
    2 * ((4 * (D * t)) ^ 12 * (A * t)) = 2 * ((4 * D) ^ 12 * A) * t ^ 13 := by
  ring

theorem moment_of_dual (h8 : ShortEighth) {ξ : ℝ} (hξ : 0 < ξ) (hs : ξ ≤ 1/128)
    (hd : DualCover ξ) : MomentBound ξ := by
  intro δ hδ
  let ε := δ / 13
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨B, hB, hb⟩ := hd
  obtain ⟨A, hA, ha⟩ := fixed_inputs h8 hξ hs he
  obtain ⟨H, hH, hh⟩ := large_flat hξ hs
  let D := 1 + 32 / ξ + B * (8 + 1 / ε)
  let T := 32 ^ 2 + H
  let W := 2 * ((4 * D) ^ 12 * A)
  have hb' := zero_lt_one.trans_le hB
  have hd' : 1 + 32 / ξ ≤ D := le_add_of_nonneg_right (by positivity)
  have hD : 1 ≤ D := (le_add_of_nonneg_right (by positivity)).trans hd'
  have hT : 1 ≤ T := hH.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hW : 0 < W := by unfold W; positivity
  let K := 4 * T ^ 6 + W
  have htK : 4 * T ^ 6 ≤ K := le_add_of_nonneg_right hW.le
  have hwK : W ≤ K := le_add_of_nonneg_left (by positivity)
  have hK : 1 ≤ K := (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 4)
    (one_le_pow₀ hT)).trans htK
  refine ⟨K, hK, ?_⟩
  intro U R L a b hu hur box
  have hr := (small_le hu).trans hur
  have hr' := zero_lt_one.trans_le hr
  have hflat (hf : ∀ n ∈ band U, levelD ξ L a b n ≤ T) :
      AxisBounds U R L (K * R ^ δ) (levelD ξ L a b) :=
    (constant_axis hu hur box.scale hT (levelD_nonneg _ _ _ _) hf).mono hr'.le
      (htK.trans (le_mul_of_one_le_right (zero_le_one.trans hK) (Real.one_le_rpow hr hδ.le)))
  rcases le_total L 1 with h | hL
  · exact hflat (fun n _ => (small_flat box h n).trans
      (le_add_of_nonneg_right (zero_le_one.trans hH)))
  rcases lt_or_ge L (U : ℝ) with hl | hl
  · obtain ⟨h₃, h₁, h₂⟩ := ha U R L a b hu hur hL hl.le box
    have hbR : B * (1 + Real.log (8 * U)) ≤ D * R ^ ε := by
      refine (mul_le_mul_of_nonneg_left (log_absorb hu hur he) hb'.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    have hor := (original_cover hξ hu hL hl.le box).mono
      (hd'.trans (le_mul_of_one_le_right (zero_le_one.trans hD) (Real.one_le_rpow hr he.le)))
    have hdu := (hb U L a b hu hL hl.le box).mono hbR
    have hmid := middle_axis hu hur hL hl (pow_large hr hD he) (pow_large hr hA he)
      hor hdu h₃ h₁ h₂
    apply hmid.mono hr'.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hwK (by positivity : 0 ≤ R ^ δ))
    have hrpow : R ^ δ = (R ^ ε) ^ 13 := by
      rw [← Real.rpow_mul_natCast hr'.le]
      congr 1
      unfold ε
      push_cast
      ring
    rw [hrpow]
    exact (factor_losses D A (R ^ ε)).le
  · exact hflat fun n hn => (hh U L a b hu hl box n hn).trans
      (le_add_of_nonneg_left (sq_nonneg _))

theorem all_of_dual (h8 : ShortEighth)
    (hd : ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/128 → DualCover ξ) : AllMoments := by
  have h (ξ : ℝ) (hξ : 0 < ξ) (hs : ξ ≤ 1/128) :=
    moment_of_dual h8 hξ hs (hd ξ hξ hs)
  exact ⟨h _ (by norm_num) (by norm_num), h _ (by norm_num) (by norm_num),
    h _ (by norm_num) (by norm_num)⟩

end Chan.Cubic.Exchange
