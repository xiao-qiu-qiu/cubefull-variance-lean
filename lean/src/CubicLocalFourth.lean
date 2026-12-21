import CubicLocalRows

/-! # The local fourth moment from the aggregated radical estimate -/

noncomputable section
open Set Chan.Transition
open scoped Real
namespace Chan.Cubic
namespace LogDiff

def cost (P C D η : ℝ) :=
  2*P*rowCost P C*(1+1/η) + 2*π*P^27*D

def budget (U : ℕ) (δ : ℝ) := (U:ℝ)^δ * (U:ℝ)^((8:ℝ)/11)

variable {P C D A ξ L a b η δ : ℝ} {U n : ℕ}

lemma cost_pos (hp : 2 ≤ P) (hc : 0 < C) (hd : 0 < D) (he : 0 < η) :
    0 < cost P C D η := by
  have h1 : 1 ≤ P := by linarith
  have h2 := Real.log_nonneg
    (show 1 ≤ 6*P^4 by linarith [one_le_pow₀ (n := 4) h1])
  unfold cost rowCost
  positivity

private lemma log_power (hu : 1 ≤ (U:ℝ)) (he : 0 < η) :
    1+Real.log U ≤ (1+1/η)*(U:ℝ)^η := by
  have h := Real.log_le_rpow_div (zero_le_one.trans hu) he
  rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
  exact add_le_add (Real.one_le_rpow hu he.le) h

lemma Box.approx (H : Box P U ξ L a b) (hc : 0 < C) (hst : Standard (P^12) C)
    (hd : 0 < D) (he : 0 < η) (hm : Multiplicity P U (D*(U:ℝ)^η)) (θ : ℝ)
    (hn : n ∈ wideBand U) :
    ‖localError U ξ θ L a b n - radicalPoly ξ (P^7) U (coeff P U ξ θ L a b) n‖ ≤
      cost P C D η * (U:ℝ)^η / Real.sqrt (smoothWidth U) := by
  have hp := H.ppos
  have hu := H.upos
  have hg := H.gpos
  have hr := H.rowCost_pos hc
  have h1 := H.discrepancy hc hst θ hn
  have h2 := H.taylor_total θ hn hm (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans ?_)
  unfold cost
  rw [add_mul, add_div]
  refine add_le_add ?_ ?_
  · rw [mul_assoc (2*P*rowCost P C)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (log_power H.u1 he) (by positivity)) (by positivity)
  rw [← mul_assoc (2*π*P^27)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.sqrt_le_self_iff.mpr (Or.inr H.gl))

private lemma norm_four {z w : ℂ} {e : ℝ} (he : ‖z-w‖ ≤ e) :
    ‖z‖^4 ≤ 16*e^4 + 16*‖w‖^4 := by
  have hz := (Osc.norm_restore z w).trans (add_le_add he le_rfl)
  rcases le_total ‖w‖ e with h | h
  · refine (pow_le_pow_left₀ (norm_nonneg z) (show ‖z‖ ≤ 2*e by linarith) 4).trans ?_
    rw [mul_pow]
    linarith [show 0 ≤ ‖w‖^4 by positivity]
  refine (pow_le_pow_left₀ (norm_nonneg z) (show ‖z‖ ≤ 2*‖w‖ by linarith) 4).trans ?_
  rw [mul_pow]
  linarith [show 0 ≤ e^4 by positivity]

private lemma discrepancy_four (hu : 1 ≤ U) (hδ : 0 < δ) (E : ℝ) :
    ((wideBand U).card:ℝ) * (16 * (E*(U:ℝ)^(δ/8)/Real.sqrt (smoothWidth U))^4) ≤
      64*E^4*budget U δ := by
  have hu' : 1 ≤ (U:ℝ) := by exact_mod_cast hu
  have hu0 : (0:ℝ) < U := by positivity
  have hg := zero_lt_one.trans_le (width_one hu)
  have hp : ((U:ℝ)^(δ/8))^4 ≤ (U:ℝ)^δ := by
    rw [← Real.rpow_mul_natCast hu0.le]
    exact Real.rpow_le_rpow_of_exponent_le hu' (by norm_num; linarith)
  have hq : U/Real.sqrt (smoothWidth U)^4 ≤ (U:ℝ)^((8:ℝ)/11) := by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt hg.le,
      (div_eq_iff (by positivity)).mpr (width_prod hu).symm]
    exact Real.rpow_le_rpow_of_exponent_le hu' (by norm_num)
  refine (mul_le_mul_of_nonneg_right (wide_card hu) (by positivity)).trans ?_
  unfold budget
  calc
    _ = 64*E^4 * (((U:ℝ)^(δ/8))^4 * (U/Real.sqrt (smoothWidth U)^4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hp hq (by positivity) (by positivity)) (by positivity)

private lemma poly_four (hu : 1 ≤ U) (A B δ : ℝ) :
    16*(A*(U:ℝ)^(δ/2)*(U:ℝ)^((8:ℝ)/11)*(B*(U:ℝ)^(δ/8))^4) =
      16*A*B^4*budget U δ := by
  have hu0 : (0:ℝ) < U := by positivity
  have he : (U:ℝ)^(δ/2)*((U:ℝ)^(δ/8))^4 = (U:ℝ)^δ := by
    rw [← Real.rpow_mul_natCast hu0.le, ← Real.rpow_add hu0]
    congr 1
    push_cast
    ring
  unfold budget
  rw [mul_pow, ← he]
  ring

lemma Box.fourth_bound (H : Box P U ξ L a b) (hc : 0 < C) (hst : Standard (P^12) C)
    (hd : 0 < D) (hδ : 0 < δ) (hm : Multiplicity P U (D*(U:ℝ)^(δ/8))) (θ : ℝ)
    (hr : ∀ (B : ℝ) (z : ℕ → ℕ → ℂ), 0 < B → SpectralCoeff (P^7) B U z →
      (∑ n ∈ wideBand U, ‖radicalPoly ξ (P^7) U z n‖^4) ≤
        A * (U:ℝ)^(δ/2) * (U:ℝ)^((8:ℝ)/11) * B^4) :
    (∑ n ∈ wideBand U, ‖localError U ξ θ L a b n‖^4) ≤
      (64*(cost P C D (δ/8))^4 + 16*A*(2*P^2*D)^4) * budget U δ := by
  have hp := H.ppos
  have hu := H.upos
  have hz := H.spectral θ hm
  rw [← mul_assoc (2*P^2)] at hz
  have hpoly := hr _ _ (by positivity) hz
  refine (Finset.sum_le_sum (fun n hn => norm_four
    (H.approx hc hst hd (by positivity) hm θ hn))).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, add_mul]
  exact add_le_add (discrepancy_four H.hu hδ _)
    ((mul_le_mul_of_nonneg_left hpoly (by norm_num : (0:ℝ) ≤ 16)).trans_eq
      (poly_four H.hu A (2*P^2*D) δ))

end LogDiff

open LogDiff in
theorem local_fourth_of_aggregate (hr : RadicalAggregate) : LocalFourth := by
  intro c C ξ δ hc hcc hξ _ hδ
  let P := 2 + 1/c + C + 2/ξ + 4*ξ
  have hc' := hc.trans_le hcc
  have hp : 2 ≤ P := by unfold P; linarith [show 0 < 1/c by positivity,show 0 < 2/ξ by positivity]
  have hp1 : 1 ≤ P := by linarith
  have hp0 : 0 < P := by linarith
  have h1 : 1/c ≤ P := by unfold P; linarith [show 0 < 2/ξ by positivity]
  have h2 : C ≤ P := by unfold P; linarith [show 0 < 1/c by positivity,show 0 < 2/ξ by positivity]
  have h3 : 2/P ≤ ξ := by
    rw [div_le_iff₀ hp0,mul_comm,← div_le_iff₀ hξ]
    unfold P
    linarith [show 0 < 1/c by positivity]
  have h4 : 4*ξ ≤ P := by unfold P; linarith [show 0 < 1/c by positivity,show 0 < 2/ξ by positivity]
  obtain ⟨J,hJ,hst⟩ := standard (P^12)
  obtain ⟨D,hD,hm⟩ := multiplicity hp (by positivity : 0 < δ/8)
  obtain ⟨A,hA,hp4⟩ := hr ξ (P^7) (δ/2) hξ (one_le_pow₀ hp1) (by positivity)
  let K := 64*(LogDiff.cost P J D (δ/8))^4 + 16*A*(2*P^2*D)^4
  refine ⟨max 1 K,le_max_left ..,?_⟩
  intro U L a b θ hu hl hscale hbox
  have hle : L/P ≤ a := by
    refine le_trans ?_ hbox.lo
    rw [div_le_iff₀ hp0]
    have he := (div_le_iff₀ hc).mp h1
    linarith only [mul_le_mul_of_nonneg_right he hbox.scale.le]
  have H : Box P U ξ L a b := ⟨hp,hu,hl,(Real.le_sqrt hbox.scale.le
    (by positivity)).mp hscale, hle, hbox.hi.trans (mul_le_mul_of_nonneg_right h2 hbox.scale.le),
    hbox.span,h3,h4⟩
  have hh := H.fourth_bound hJ hst hD hδ (hm U hu) θ (fun B z => hp4 U B z hu)
  rw [mul_assoc (max 1 K)]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ K) (by unfold budget; positivity))

end Chan.Cubic
