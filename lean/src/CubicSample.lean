import CubicMass

/-! # Finite sampling on arbitrary half-open intervals -/

noncomputable section
open Set MeasureTheory Chan.Transition
open scoped Real
namespace Chan.Cubic.Osc

def mode (a b : ℝ) (f : ℝ → ℝ) (k : ℤ) :=
  ∫ x in a..b, exponential (f x - k * x)

def cut (R : ℝ) := ⌈R ^ 4⌉₊

lemma cut_ge {R : ℝ} (hR : 2 ≤ R) : R ≤ (cut R : ℝ) := by
  exact (le_self_pow₀ (by linarith : 1 ≤ R) (by decide : (4 : ℕ) ≠ 0)).trans (Nat.le_ceil _)

lemma cut_pos {R : ℝ} (hR : 2 ≤ R) : 0 < cut R := by
  exact_mod_cast (lt_of_lt_of_le (by linarith : 0 < R) (cut_ge hR))

private lemma cells (G : ℝ → ℂ) (hg : Continuous G) (u v : ℤ) (huv : u ≤ v) :
    (∑ n ∈ Finset.Ioc u v, ∫ x in (n:ℝ)-1/2..(n:ℝ)+1/2, G x) =
      ∫ x in (u:ℝ)+1/2..(v:ℝ)+1/2, G x := by
  have hv : v = u + ((v-u).toNat : ℤ) := by omega
  generalize (v-u).toNat = m at hv
  subst v
  clear huv
  induction m with
  | zero => simp
  | succ m ih =>
    have he : Finset.Ioc u (u + ((m+1 : ℕ):ℤ)) =
        insert (u + (m:ℤ) + 1) (Finset.Ioc u (u + m)) := by
      ext
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp), ih, add_comm]
    have h : ((u + (m:ℤ) + 1 : ℤ):ℝ) - 1/2 = ((u + m : ℤ):ℝ) + 1/2 := by
      push_cast
      ring
    rw [h, intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    simp only [Nat.cast_succ, add_assoc]

lemma card_floor {a b : ℝ} (hab : a ≤ b) :
    ((Finset.Ioc ⌊a⌋ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  rw [Int.card_Ioc, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr
    (Int.floor_mono hab)), Int.cast_sub]
  linarith [Int.floor_le b, Int.lt_floor_add_one a]

private lemma sample_aux {a b R : ℝ} (hR : 2 ≤ R) (hab : a ≤ b) (hlen : b-a+1 ≤ R)
    {g : ℝ → ℂ} (hg : Continuous g) (hn : ∀ x, ‖g x‖ = 1)
    (hl : ∀ x y, ‖g x-g y‖ ≤ 2*π*R * |x-y|) :
    ‖(∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, g n) - (∫ x in a..b, g x * ker (cut R) x)‖ ≤ 4*π+2 := by
  let G := fun x => g x * ker (cut R) x
  let d (x : ℝ) := (⌊x⌋:ℝ) + 1/2
  have hc : Continuous G := hg.mul (Complex.continuous_ofReal.comp (cont_ker _))
  have hi := hc.intervalIntegrable (μ := volume)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ x in d a..d b, G x) _).trans
    (add_le_add ?_ ?_)
  · rw [← cells G hc _ _ (Int.floor_mono hab), ← Finset.sum_sub_distrib]
    have hr : 0 < R := by linarith
    have ht : (R^2)^2 ≤ (cut R : ℝ) := by rw [← pow_mul]; exact Nat.le_ceil _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ =>
      cell_bound (by positivity) (by positivity) ht hg hl n)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ((card_floor hab).trans hlen)
      (by positivity)).trans_eq (by field_simp; ring)
  change ‖(∫ x in d a..d b, G x) - (∫ x in a..b, G x)‖ ≤ 2
  rw [intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _)]
  have hs (x : ℝ) : ‖∫ t in d x..x, G t‖ ≤ 1 := by
    apply ker_short (cut_pos hR) hn
    unfold d
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  exact (norm_sub_le _ _).trans ((add_le_add (hs a) (hs b)).trans_eq (by norm_num))

lemma sample {a b R : ℝ} {f p : ℝ → ℝ} (hR : 2 ≤ R) (hab : a ≤ b) (hlen : b-a+1 ≤ R)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (p x) x) (hp : ∀ x ∈ Icc a b, |p x| ≤ R) :
    ‖(∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, exponential (f n)) -
      ∑ k ∈ freq (cut R), (wt (cut R) k : ℂ) * mode a b f k‖ ≤ 4*π+2 := by
  let c (x : ℝ) := max a (min b x)
  have hc : ∀ x, c x ∈ Icc a b :=
    fun _ => ⟨le_max_left .., max_le hab (min_le_left ..)⟩
  have he (x : ℝ) (hx : x ∈ Icc a b) : c x = x :=
    (congrArg (max a) (min_eq_right hx.2)).trans (max_eq_right hx.1)
  let g := fun x => exponential (f (c x))
  have hg : Continuous g := (phase_cont hf).comp_continuous (by unfold c; fun_prop) hc
  have hl (x y : ℝ) : ‖g x - g y‖ ≤ 2*π*R * |x-y| := by
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hf t ht).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hp t ht) (hc y) (hc x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    refine (Fresnel.phase_sub_le _ _).trans ?_
    rw [mul_assoc (2*π) R]
    have hr : 0 ≤ R := by linarith
    refine mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left ?_ hr)) (by positivity)
    unfold c
    refine (abs_max_sub_max_le_max ..).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max ..).trans (by simp)
  have h := sample_aux hR hab hlen hg (fun _ => Fresnel.phase_norm _) hl
  rw [ker_integral (cut_pos hR) hg] at h
  convert h using 3
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hna,hnb⟩ := Finset.mem_Ioc.mp hn
    unfold g
    rw [he n ⟨(Int.floor_lt.mp hna).le, Int.le_floor.mp hnb⟩]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  dsimp only [g]
  rw [he x hx, sub_eq_add_neg, neg_mul, exp_add]

end Chan.Cubic.Osc
