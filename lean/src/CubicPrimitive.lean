import CubicRescale
import CubicPath
import CubicBV

/-! From one height block to arbitrary intervals and fixed BV weights. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Chan.Cubic

variable {α : Type} {l : Filter α} {f : α → ℝ → ℝ} {a b c : ℝ}

def SmallIntegral (l : Filter α) (a b : ℝ) (f : α → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ y ∈ Icc a b, |∫ u in Ioc a y, f i u| ≤ ε

namespace SmallIntegral

theorem join (hab : a ≤ b) (hi : ∀ i x y, IntegrableOn (f i) (Ioc x y))
    (h : SmallIntegral l a b f) (h' : SmallIntegral l b c f) :
    SmallIntegral l a c f := by
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε),h' (ε/2) (half_pos hε)] with i h1 h2
  intro y hy
  rcases le_total y b with hb|hb
  · exact (h1 y ⟨hy.1,hb⟩).trans (half_le_self hε.le)
  have hd : Disjoint (Ioc a b) (Ioc b y) :=
    Set.disjoint_left.mpr fun _ hu hv => (not_lt_of_ge hu.2) hv.1
  rw [← Ioc_union_Ioc_eq_Ioc hab hb,setIntegral_union hd measurableSet_Ioc (hi ..) (hi ..)]
  exact (abs_add_le ..).trans ((add_le_add (h1 b ⟨hab,le_rfl⟩) (h2 y ⟨hb,hy.2⟩)).trans_eq
    (add_halves ε))

theorem restrict (h : SmallIntegral l a c f) (hbc : b ≤ c) : SmallIntegral l a b f := by
  intro ε hε
  filter_upwards [h ε hε] with i hi
  exact fun y hy => hi y ⟨hy.1,hy.2.trans hbc⟩

theorem cover (b : ℝ) (ha : 0 < a) (hi : ∀ i x y, IntegrableOn (f i) (Ioc x y))
    (h : ∀ x : ℝ, 0 < x → SmallIntegral l x (x*Real.sqrt 2) f) :
    SmallIntegral l a b f := by
  have hs : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have hg (n : ℕ) : SmallIntegral l a (a * Real.sqrt 2 ^ (n+1)) f := by
    induction n with
    | zero => simpa using h a ha
    | succ n ih =>
      rw [pow_succ _ (n+1),← mul_assoc]
      exact ih.join (le_mul_of_one_le_right ha.le (one_le_pow₀ hs.le)) hi (h _ (by positivity))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b/a) hs
  refine (hg n).restrict ?_
  rw [mul_comm a,← div_le_iff₀ ha]
  exact hn.le.trans (pow_le_pow_right₀ hs.le (by omega))

end SmallIntegral

variable {T H : α → ℝ} {ε : ℝ}

theorem small_block (hm : AllMoments) (ha : 0 < a) (hε : 0 < ε)
    (ht : Tendsto T l atTop) (hh : Tendsto H l atTop)
    (hr : ∀ᶠ i in l, H i ≤ (T i)^((7:ℝ)/16-ε)) :
    SmallIntegral l a (a*Real.sqrt 2) (fun i => draw (T i) (H i)) ∧
    SmallIntegral l a (a*Real.sqrt 2) (fun i => deviation (T i) (H i)) := by
  obtain ⟨J,K,_,_,h⟩ := scaled_law hm
  obtain ⟨hs,hj⟩ := short_path ha hε ht hh hr
  have h0 := rate_zero hj (a*K)
  have h1 : Tendsto (fun i => a * |diag (H i) / (H i)^((3:ℝ)/4) - V₃|) l (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,abs_zero,mul_zero] using
      (((diagonal_limit.comp hh).sub_const V₃).abs.const_mul a)
  have h2 := h0.add h1
  rw [zero_add] at h2
  constructor
  · intro δ hδ
    filter_upwards [hs,hj.eventually (eventually_ge_atTop J),ht.eventually (eventually_gt_atTop 0),
      h0.eventually (gt_mem_nhds hδ)] with i hS hJ hT hδ'
    exact fun y hy => (h ha hT hS hJ y hy).1.trans hδ'.le
  · intro δ hδ
    filter_upwards [hs,hj.eventually (eventually_ge_atTop J),ht.eventually (eventually_gt_atTop 0),
      h2.eventually (gt_mem_nhds hδ)] with i hS hJ hT hδ'
    exact fun y hy => (h ha hT hS hJ y hy).2.trans hδ'.le

theorem weighted_mean (hm : AllMoments) (ha : 0 < a) (hab : a < b) (hε : 0 < ε)
    (ht : Tendsto T l atTop) (hh : Tendsto H l atTop)
    (hr : ∀ᶠ i in l, H i ≤ (T i)^((7:ℝ)/16-ε))
    (w : ℝ → ℝ) (hw : BoundedVariationOn w (Icc a b)) :
    Tendsto (fun i => ∫ u in Ioc a b, w u * draw (T i) (H i) u) l (𝓝 0) := by
  refine bv_transfer hab.le hw (fun i => (draw_int ..).1) ?_
  exact SmallIntegral.cover b ha (fun i _ _ => (draw_int (T i) (H i) ..).1)
    (fun _ hx => (small_block hm hx hε ht hh hr).1)

theorem weighted_variance (hm : AllMoments) (ha : 0 < a) (hab : a < b) (hε : 0 < ε)
    (ht : Tendsto T l atTop) (hh : Tendsto H l atTop)
    (hr : ∀ᶠ i in l, H i ≤ (T i)^((7:ℝ)/16-ε))
    (w : ℝ → ℝ) (hw : BoundedVariationOn w (Icc a b)) :
    Tendsto (fun i => ∫ u in Ioc a b, w u * draw (T i) (H i) u ^ 2) l
      (𝓝 (V₃ * ∫ u in Ioc a b, w u)) := by
  have hp := SmallIntegral.cover (l := l) (f := fun i => deviation (T i) (H i))
    b ha (fun _ _ _ => deviation_int ..) (fun _ hx => (small_block hm hx hε ht hh hr).2)
  have h := bv_transfer hab.le hw (fun i => deviation_int (T i) (H i) a b) hp
  have h' := h.add_const (V₃ * ∫ u in Ioc a b, w u)
  rw [zero_add] at h'
  refine h'.congr' (Eventually.of_forall fun i => ?_)
  have hu := bv_integrable hab.le hw (draw_int (T i) (H i) a b).2
  have hv := bv_integrable hab.le hw
    (integrableOn_const (C := V₃) (measure_Ioc_lt_top (μ := volume)).ne)
  simp only [deviation,mul_sub]
  rw [integral_sub hu hv,integral_mul_const,mul_comm V₃,sub_add_cancel]

end Chan.Cubic
