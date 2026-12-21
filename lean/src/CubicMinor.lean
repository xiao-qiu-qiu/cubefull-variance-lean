import CubicCore
import CubicRegular
import CubicSmallFourier
import CubicDiagKernel
import ChanBlockWindow

/-! Bounding the minor small rectangles by their populations. -/

noncomputable section
open MeasureTheory Finset
namespace Chan.Cubic

def CrossEstimate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (T H : ℝ) (S : Finset Base),
    Short T H → (Dominant T H S ∨ Minor T H S) →
    crossWeight T (harmonics T H) S ≤ K * H ^ ((3:ℝ)/4) / (T/H) ^ ((1:ℝ)/400)

lemma upper_end {T : ℝ} (ht : 0 < T) : T * Real.sqrt 2 ≤ 2*T := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right Block.sqrt_two_le ht.le

lemma lower_end {T : ℝ} (ht : 0 < T) : T ≤ T * Real.sqrt 2 :=
  le_mul_of_one_le_right ht.le (Real.one_le_sqrt.mpr (by norm_num))

lemma sub_energy {T : ℝ} (ht : 0 < T) {f g : ℝ → ℝ} (hf : Regular f) (hg : Regular g) :
    energy T (fun t => f t - g t) ≤ 2*energy T f + 2*energy T g := by
  change avg T (fun t => (f t - g t)^2) ≤ 2 * avg T (fun t => f t^2) + 2 * avg T (fun t => g t^2)
  rw [← avg_scale,← avg_scale,← avg_add ht (hf.square.scale _) (hg.square.scale _)]
  refine avg_mono ht (hf.sub hg).square ((hf.square.scale _).add (hg.square.scale _)) ?_
  intro t _
  nlinarith [sq_nonneg (f t + g t)]

lemma energy_upper {T : ℝ} (ht : 0 < T) {f : ℝ → ℝ} (hf : Regular f) :
    energy T f ≤ 4 * ((∫ t in Set.Ioc T (T * Real.sqrt 2), (f t)^2) / T) := by
  have hu := hf.square.on_Ioc T (T * Real.sqrt 2)
  have hw := hf.square.wt ht
  rw [energy,div_le_iff₀ (by positivity)]
  refine le_trans (setIntegral_mono_on hw (hu.const_mul (4*T)) measurableSet_Ioc ?_) ?_
  · intro t ht'
    exact mul_le_mul_of_nonneg_right (by linarith [ht'.2,upper_end ht]) (sq_nonneg _)
  · rw [integral_const_mul]
    field_simp
    exact le_rfl

lemma minor_mass {T H : ℝ} {S : Finset Base} (hs : Short T H) (hm : Minor T H S) :
    ∑ i ∈ S, F (H / base i) ≤ 4 * H^((3:ℝ)/4) / (T/H)^((1:ℝ)/100) := by
  obtain ⟨X,Y,hx,hy,hxy,h⟩ := hm
  have hsub : S ⊆ Icc 1 ⌊X⌋₊ ×ˢ Icc 1 ⌊Y⌋₊ := by
    intro i hi
    obtain ⟨hg,_,hb,hc⟩ := h i hi
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hg.1.ne_zero,
      Nat.le_floor hb⟩,mem_Icc.mpr ⟨Nat.pos_of_ne_zero hg.2.1.ne_zero,Nat.le_floor hc⟩⟩
  have hm : (S.card:ℝ) ≤ (⌊X⌋₊:ℝ) * ⌊Y⌋₊ := by
    have hh := card_le_card hsub
    simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel] at hh
    exact_mod_cast hh
  calc
    _ ≤ ∑ _i ∈ S, (1:ℝ) := by
      refine sum_le_sum fun i _ => (Diag.F_le_min ?_).trans (min_le_left ..)
      have := hs.hpos
      unfold base period
      positivity
    _ = (S.card:ℝ) := by simp
    _ ≤ _ := hm.trans ((mul_le_mul (Nat.floor_le (by linarith)) (Nat.floor_le (by linarith))
      (Nat.cast_nonneg _) (by linarith)).trans hxy)

lemma Short.weaken {T H : ℝ} (hs : Short T H) {x a b : ℝ} (hx : 0 ≤ x) (hab : a ≤ b) :
    x / (T/H)^b ≤ x / (T/H)^a := by
  have := hs.jpos
  exact div_le_div_of_nonneg_left hx (by positivity) (Real.rpow_le_rpow_of_exponent_le hs.joint hab)

theorem minor_energy (hc : CrossEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H : ℝ} {S : Finset Base}, Short T H → Minor T H S →
      energy T (part H S) ≤ C * H^((3:ℝ)/4) / (T/H)^((1:ℝ)/100000) := by
  obtain ⟨K,hK,hk⟩ := hc
  obtain ⟨A,hA,ha⟩ := small_second hK
  refine ⟨4*(A+4),by positivity,?_⟩
  intro T H S hs hm
  let L := T * Real.sqrt 2
  have ht := hs.tpos
  have hh := hs.hpos
  have hj := hs.jpos
  have hL : T ≤ L := lower_end ht
  have hu : L ≤ 2*T := upper_end ht
  have he := (le_abs_self _).trans (ha T H L S hs hL hu (Or.inr hm) (hk T H S hs (Or.inr hm)))
  have hm' := mul_le_mul_of_nonneg_left (minor_mass hs hm) (div_nonneg (sub_nonneg.mpr hL) ht.le)
  have hsize : (L-T)/T ≤ 1 := (div_le_one ht).mpr (by linarith)
  have hdiag := hm'.trans (mul_le_of_le_one_left (by positivity) hsize)
  have h1 := hs.weaken (by positivity : 0 ≤ A * H ^ ((3:ℝ)/4))
    (by norm_num : (1:ℝ)/100000 ≤ 1/800)
  have h2 := hs.weaken (by positivity : 0 ≤ 4 * H ^ ((3:ℝ)/4))
    (by norm_num : (1:ℝ)/100000 ≤ 1/100)
  refine (energy_upper ht (part_regular H S)).trans ?_
  change 4 * ((∫ t in Set.Ioc T L, (part H S t)^2) / T) ≤ _
  simp only [div_eq_mul_inv] at he hdiag h1 h2 ⊢
  linarith only [he,hdiag,h1,h2]

end Chan.Cubic
