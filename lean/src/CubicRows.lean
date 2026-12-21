import CubicRowExpansion
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Cube-full rows beyond the end of the window

On these boxes the sawtooth difference is exactly the negative continuous
length. Monotonicity saves the length of the fourth-power axis, while the
trivial length estimate still applies on subunit intervals.
-/

noncomputable section
open MeasureTheory Set
namespace Chan.Cubic

private lemma lattice_sum_bound {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) {f : ℕ → ℝ}
    (hf : ∀ n ∈ lattice L (2 * L), |f n| ≤ M) :
    |∑ n ∈ lattice L (2 * L), f n| ≤ 2 * L * M := by
  have hc : ((lattice L (2 * L)).card : ℝ) ≤ 2 * L := by
    rw [lattice, Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ M hf).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hM

private lemma interval_abs_bound {a b M : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, |f x| ≤ M) :
    |∫ x in a..b, f x| ≤ M * (b - a) := by
  rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hab]
  exact fun x hx => (Real.norm_eq_abs _).le.trans (hf x (Ioc_subset_Icc_self hx))

/-- At integer endpoints the upper and lower sums differ by a telescoping sum. -/
private lemma integer_discrepancy {a b : ℕ} (hab : a ≤ b) {f : ℝ → ℝ} {M : ℝ}
    (hf : MonotoneOn f (Icc (a : ℝ) b)) (hb : ∀ x ∈ Icc (a : ℝ) b, |f x| ≤ M) :
    |(∑ n ∈ Finset.Ioc a b, f n) - ∫ x in (a : ℝ)..b, f x| ≤ 2 * M := by
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  have he := Finset.sum_Ico_sub (fun n : ℕ => f n) hab
  rw [Finset.sum_sub_distrib] at he
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, ← Finset.sum_Ico_add' (fun n : ℕ => f n) a b 1,
    abs_of_nonneg (sub_nonneg.mpr (hf.integral_le_sum_Ico hab))]
  refine (sub_le_sub_left (hf.sum_le_integral_Ico hab) _).trans ?_
  rw [he]
  linarith only [(abs_le.mp (hb a ⟨le_rfl, hab'⟩)).1, (abs_le.mp (hb b ⟨hab', le_rfl⟩)).2]

/-- The two fractional boundary strips each have length at most one. -/
private lemma floor_discrepancy {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Icc (⌊L⌋₊ : ℝ) (2 * L)))
    (hb : ∀ x ∈ Icc (⌊L⌋₊ : ℝ) (2 * L), |f x| ≤ M) :
    |Chan.D L (2 * L) f| ≤ 4 * M := by
  let a := ⌊L⌋₊
  let b := ⌊2 * L⌋₊
  have hll : L ≤ 2 * L := by linarith
  have ha : (a : ℝ) ≤ L := Nat.floor_le hL
  have hbt : (b : ℝ) ≤ 2 * L := Nat.floor_le (by positivity)
  have hab : a ≤ b := Nat.floor_mono hll
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  have hi {u v : ℝ} (hu : (a : ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ 2 * L) :
      IntervalIntegrable f volume u v := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact hf.mono (Icc_subset_Icc hu hv)
  have edge {x : ℝ} (hx : (a : ℝ) ≤ ⌊x⌋₊) (hn : 0 ≤ x) (ht : x ≤ 2 * L) :
      |∫ u in (⌊x⌋₊ : ℝ)..x, f u| ≤ M := by
    refine (interval_abs_bound (Nat.floor_le hn) (fun u hu => hb u (Icc_subset_Icc hx ht hu))).trans ?_
    exact mul_le_of_le_one_right hM (Nat.self_sub_floor_lt_one x).le
  have hleft := edge le_rfl hL hll
  have hright := edge hab' (by positivity : 0 ≤ 2 * L) le_rfl
  have hmid := integer_discrepancy hab (hf.mono (Icc_subset_Icc le_rfl hbt))
    (fun u hu => hb u (Icc_subset_Icc le_rfl hbt hu))
  have hl := intervalIntegral.integral_add_adjacent_intervals
    (hi le_rfl ha hll) (hi ha hll le_rfl)
  have hr := intervalIntegral.integral_add_adjacent_intervals
    (hi le_rfl hab' hbt) (hi hab' hbt le_rfl)
  rw [Chan.D, ← intervalIntegral.integral_of_le hll]
  rw [abs_le] at hleft hright hmid ⊢
  constructor <;> linarith only [hleft, hright, hmid, hl, hr]

/-- A bounded increasing function has discrepancy controlled by the normalizing mass.
The estimate is uniform in the fractional parts of both endpoints. -/
theorem abs_D_mono_mass {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Icc L (2 * L))) (hb : ∀ x ∈ Icc L (2 * L), |f x| ≤ M) :
    |Chan.D L (2 * L) f| ≤ 4 * M * mass L := by
  have hll : L ≤ 2 * L := by linarith
  rcases le_total L 1 with h | h
  · have hs := lattice_sum_bound hL hM (f := fun n => f n)
      (fun n hn => hb n (Ioc_subset_Icc_self (in_lattice hL hn)))
    have hi := interval_abs_bound hll hb
    rw [mass, min_eq_left (Real.le_sqrt_self_iff.mpr h), Chan.D,
      ← intervalIntegral.integral_of_le hll]
    rw [abs_le] at hs hi ⊢
    unfold lattice at hs
    constructor <;> linarith only [hs, hi, mul_nonneg hM hL]
  · let F (x : ℝ) := f (max L x)
    have hmem {x : ℝ} (hx : x ∈ Icc (⌊L⌋₊ : ℝ) (2 * L)) : max L x ∈ Icc L (2 * L) :=
      ⟨le_max_left _ _, max_le hll hx.2⟩
    have hF : MonotoneOn F (Icc (⌊L⌋₊ : ℝ) (2 * L)) :=
      fun _ hx _ hy hxy => hf (hmem hx) (hmem hy) (max_le_max le_rfl hxy)
    have he : EqOn f F (Ioc L (2 * L)) := fun x hx => by simp only [F, max_eq_right hx.1.le]
    rw [Block.D_congr hL he, mass, min_eq_right (Real.sqrt_le_self_iff.mpr (.inr h))]
    exact (floor_discrepancy hL hM hF (fun _ hx => hb _ (hmem hx))).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr h))

/-- Before the first positive lattice point, the sawtooth difference is linear. -/
theorem diff_of_window_lt_period {H t P : ℝ} (hH : 0 ≤ H) (ht : 0 ≤ t) (hp : t + H < P) :
    diff H P t = -(H / P) := by
  have hp' := (add_nonneg ht hH).trans_lt hp
  have hz {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ t + H) : ⌊x / P⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hx hp'.le, (div_lt_one hp').mpr (hx'.trans_lt hp)⟩
  rw [diff, saw, saw, hz (add_nonneg ht hH) le_rfl, hz ht (le_add_of_nonneg_right hH)]
  ring

/-- The individual row estimate for arbitrary positive real dilations. -/
theorem row_far_bound {B D h k H t : ℝ} (hb : 0 < B) (hd : 0 < D)
    (hh : 0 < h) (hk : 0 < k) (hH : 0 ≤ H) (ht : 0 ≤ t) (hfar : t + H < period B D) :
    |row H B D h k t| ≤ 8 * (H / period B D) * mass (B / h) * (D / k) := by
  have hp := period_pos hb hd
  have hM : 0 ≤ H / period B D := div_nonneg hH hp.le
  have hm : 0 ≤ mass (B / h) := by unfold mass; positivity
  rw [row]
  refine (lattice_sum_bound (div_pos hd hk).le
    (show 0 ≤ 4 * (H / period B D) * mass (B / h) by positivity) ?_).trans_eq (by ring)
  intro n hn
  have hy := scale_lattice hk (in_lattice (div_pos hd hk).le hn)
  have hx {x : ℝ} (hx : x ∈ Icc (B / h) (2 * (B / h))) : B ≤ h * x := by
    rw [mul_comm]
    exact (div_le_iff₀ hh).mp hx.1
  have hlo {x : ℝ} (hx' : x ∈ Icc (B / h) (2 * (B / h))) :
      period B D ≤ period (h * x) (k * n) :=
    period_mono hb.le hd.le (hx hx') hy.1.le
  apply abs_D_mono_mass (div_pos hb hh).le hM
  · intro x h₁ y h₂ hxy
    dsimp only
    rw [diff_of_window_lt_period hH ht (hfar.trans_le (hlo h₁)),
      diff_of_window_lt_period hH ht (hfar.trans_le (hlo h₂))]
    exact neg_le_neg (div_le_div_of_nonneg_left hH (hp.trans_le (hlo h₁))
      (period_mono (hb.le.trans (hx h₁)) (hd.le.trans hy.1.le)
        (mul_le_mul_of_nonneg_left hxy hh.le) le_rfl))
  · intro x hx'
    rw [diff_of_window_lt_period hH ht (hfar.trans_le (hlo hx')), abs_neg,
      abs_of_nonneg (div_nonneg hH (hp.le.trans (hlo hx')))]
    exact div_le_div_of_nonneg_left hH hp (hlo hx')

/-- A bound for the whole weighted sieve, with both indices unrestricted. -/
theorem tsum_g_mass_le {B D δ : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    (∑' i : Base, |g i.1 i.2| * mass (B / i.1) * mass (D / i.2)) ≤
      (∑' i : Base, |g i.1 i.2| / ((i.1 : ℝ) * i.2) ^ ((1 : ℝ) / 2 + δ)) *
        (B * D) ^ ((1 : ℝ) / 2 + δ) := by
  let f (i : Base) := |g i.1 i.2| * mass (B / i.1) * mass (D / i.2)
  have hs : Summable f := summable_g_min hb hd
  calc
    _ = ∑' i : Base, f i.swap := ((Equiv.prodComm ℕ ℕ).tsum_eq f).symm
    _ ≤ _ := by
      rw [hs.prod_symm.tsum_prod]
      exact hasSum_le_of_sum_le hs.prod_symm.prod.hasSum
        (fun s => sum_tsum_g_min_le s hb hd hδ hδ')

/-- Restoring the normalization on the discrete fifth-power axis. -/
theorem div_le_sqrt_mul_mass {D k : ℝ} (hd : 1 / 2 ≤ D) (hk : 1 ≤ k) :
    D / k ≤ 2 * Real.sqrt D * mass (D / k) := by
  have hd' : 0 ≤ D := by linarith
  have hx := div_nonneg hd' (zero_le_one.trans hk)
  rcases le_total (D / k) 1 with h | h
  · have hlow : 1 / 2 ≤ Real.sqrt D := (Real.le_sqrt' (by norm_num)).mpr (by linarith)
    rw [mass, min_eq_left (Real.le_sqrt_self_iff.mpr h)]
    exact le_mul_of_one_le_left hx (by linarith)
  · rw [mass, min_eq_right (Real.sqrt_le_self_iff.mpr (.inr h))]
    have he : Real.sqrt (D / k) ≤ 2 * Real.sqrt D :=
      (Real.sqrt_le_sqrt (div_le_self hd' hk)).trans (by linarith [Real.sqrt_nonneg D])
    exact (Real.mul_self_sqrt hx).symm.le.trans
      (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))

private lemma row_norm_le {B D H t : ℝ} (hb : 0 < B) (hd : 1 / 2 ≤ D)
    (hH : 0 ≤ H) (ht : 0 ≤ t) (hfar : t + H < period B D) (i : Base) :
    ‖g i.1 i.2 * row H B D i.1 i.2 t‖ ≤
      16 * (H / period B D) * Real.sqrt D *
        (|g i.1 i.2| * mass (B / i.1) * mass (D / i.2)) := by
  rcases i with ⟨h, k⟩
  rcases h.eq_zero_or_pos with rfl | hh
  · simp
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  have hd' : 0 < D := by linarith
  have hh' : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hp := period_pos hb hd'
  have hm : 0 ≤ mass (B / h) := by unfold mass; positivity
  rw [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ |g h k| * (8 * (H / period B D) * mass (B / h) * (D / k)) :=
      mul_le_mul_of_nonneg_left (row_far_bound hb hd' hh' hk' hH ht hfar) (abs_nonneg _)
    _ ≤ |g h k| * (8 * (H / period B D) * mass (B / h) *
        (2 * Real.sqrt D * mass (D / k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_sqrt_mul_mass hd (Nat.one_le_cast.mpr hk)) (by positivity)) (abs_nonneg _)
    _ = _ := by dsimp only; ring

/-- Uniform tail estimate for a full dyadic box. The constant depends only on the loss. -/
theorem residual_far_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ H t B D : ℝ, 0 ≤ H → 0 ≤ t → 1 / 2 ≤ B → 1 / 2 ≤ D →
      t + H < period B D →
      |residual H B D t| ≤ C * (H / period B D) * Real.sqrt D * (B * D) ^ ((1 : ℝ) / 2 + δ) := by
  let S := ∑' i : Base, |g i.1 i.2| / ((i.1 : ℝ) * i.2) ^ ((1 : ℝ) / 2 + δ)
  have hS : 0 < S := (summable_g_weighted hδ).tsum_pos (fun _ => by positivity)
    (1, 1) (by simp [g])
  refine ⟨16 * S, by positivity, ?_⟩
  intro H t B D hH ht hb hd hfar
  have hb' : 0 < B := by linarith
  have hd' : 0 < D := by linarith
  have hp := period_pos hb' hd'
  have hs : Summable (fun i : Base => |g i.1 i.2| * mass (B / i.1) * mass (D / i.2)) :=
    summable_g_min hb'.le hd'.le
  have hr := (row_expansion hb' hd' H t).norm_le_of_bounded
    (hs.hasSum.mul_left (16 * (H / period B D) * Real.sqrt D))
    (row_norm_le hb' hd hH ht hfar)
  rw [Real.norm_eq_abs] at hr
  refine hr.trans ((mul_le_mul_of_nonneg_left (tsum_g_mass_le hb'.le hd'.le hδ hδ')
    (by positivity)).trans_eq ?_)
  unfold S
  ring

end Chan.Cubic
