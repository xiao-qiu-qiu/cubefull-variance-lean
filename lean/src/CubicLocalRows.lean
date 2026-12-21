import CubicLocalTaylor
import CubicLocalError
import CubicPolyDefs
import CubicDivisors

/-! # Collecting the product index and controlling its multiplicity -/

noncomputable section
open Set Chan.Transition
open scoped Real
namespace Chan.Cubic.LogDiff

def shifts (P : ℝ) (U : ℕ) (L a b : ℝ) (m : ℕ) :=
  (rows P U L a b).filter fun h => h ∣ m

def coeff (P : ℝ) (U : ℕ) (ξ θ L a b : ℝ) (m n : ℕ) :=
  ∑ h ∈ shifts P U L a b m, pair U ξ θ L a b h (m/h) n

def Multiplicity (P : ℝ) (U : ℕ) (D : ℝ) : Prop :=
  ∀ m ∈ spectrumSet (P^7) U, (m.divisors.card:ℝ) ≤ D

variable {P ξ L a b D η : ℝ} {U h k m n : ℕ}

lemma spectrum_mem (hm : m ∈ spectrumSet (P^7) U) : 1 ≤ m ∧ m ≤ cap P U :=
  Finset.mem_Icc.mp hm

lemma multiplicity (hp : 2 ≤ P) (he : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ U : ℕ, 1 ≤ U → Multiplicity P U (D*(U:ℝ)^η) := by
  obtain ⟨A,hA,hd⟩ := divisor_bound he
  refine ⟨A*(P^7)^η, by positivity, ?_⟩
  intro U hu m hm
  obtain ⟨hl,hr⟩ := spectrum_mem hm
  have hm' : (m:ℝ) ≤ ceilingM P U := (Nat.le_floor_iff' (by omega : m ≠ 0)).mp hr
  refine (hd m hl).trans ?_
  rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (hm'.trans (ceiling_le hp hu).2) he.le) hA.le

lemma shifts_card (hd : Multiplicity P U D) (hm : m ∈ spectrumSet (P^7) U) :
    ((shifts P U L a b m).card:ℝ) ≤ D := by
  refine le_trans ?_ (hd m hm)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro h hh
  exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hh).2,
    (show 0 < m from (spectrum_mem hm).1).ne'⟩

lemma parts (hm : m ∈ spectrumSet (P^7) U) (hh : h ∈ shifts P U L a b m) :
    1 ≤ h ∧ 1 ≤ m/h ∧ h*(m/h) = m ∧ (m:ℝ) ≤ h*((m/h:ℕ):ℝ) := by
  obtain ⟨hr,hdiv⟩ := Finset.mem_filter.mp hh
  have he := Nat.mul_div_cancel' hdiv
  have hm0 := (spectrum_mem hm).1
  exact ⟨(row_mem hr).1, Nat.div_pos (Nat.le_of_dvd hm0 hdiv) (row_mem hr).1, he,
    by rw [← Nat.cast_mul, he]⟩

lemma fourth_real {x : ℝ} (hx : 0 < x) : fourth x = x^((1:ℝ)/4) := by
  unfold fourth
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hx.le]
  norm_num

namespace Box
variable (H : Box P U ξ L a b)
include H

private lemma row_products (θ : ℝ) (hn : n ∈ wideBand U) (hh : h ∈ rows P U L a b) :
    exponential (θ*h) * main (cap P U) (smoothWidth U) ξ a b h (ξ*n) / (L:ℂ) =
      ∑ m ∈ (spectrumSet (P^7) U).filter (fun m => h ∣ m),
        exactPair U ξ θ L a b h (m/h) n := by
  let S := (spectrumSet (P^7) U).filter (fun m => h ∣ m)
  let X (k : ℕ) := point (ξ*n) h k
  let T := S.filter fun m => X (m/h) ∈ Ioc a (b-h)
  have ht := H.time (band_mem H.hu hn).1
  have hh1 := (row_mem hh).1
  have hh0 : (0:ℝ) < h := by positivity
  have he : (∑ m ∈ T, exactPair U ξ θ L a b h (m/h) n) =
      ∑ m ∈ S, exactPair U ξ θ L a b h (m/h) n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hnot
    have he' : X (m/h) ∉ Ioc a (b-h) := fun hx => hnot (Finset.mem_filter.mpr ⟨hm,hx⟩)
    unfold X at he'
    simp only [exactPair, ite_eq_right he']
  rw [← he,main,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_bij' (fun k _ => h*k) (fun m _ => m/h) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1,hx⟩ := Finset.mem_filter.mp hk
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk1).1
    have hs := point_speed (H.tpos ht) hh0 (show 0 < (k:ℝ) by positivity)
    have hc := H.cap_mul ht hh (Ioc_subset_Icc_self hx) hs
    have hm : h*k ∈ spectrumSet (P^7) U := Finset.mem_Icc.mpr ⟨Nat.mul_pos hh1 hk0,hc⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,dvd_mul_right ..⟩,
      by rw [Nat.mul_div_cancel_left _ hh1]; exact hx⟩
  · intro m hm
    obtain ⟨hm',hx⟩ := Finset.mem_filter.mp hm
    obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hm'
    obtain ⟨hl,hr⟩ := spectrum_mem hs
    have hm0 := Nat.div_pos (Nat.le_of_dvd hl hd) hh1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hm0,(Nat.div_le_self _ _).trans hr⟩, hx⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ hh1
  · exact fun _ hm => Nat.mul_div_cancel' (Finset.mem_filter.mp
      (Finset.mem_filter.mp hm).1).2
  intro k hk
  rw [Nat.mul_div_cancel_left _ hh1]
  simp only [exactPair, ite_eq_left (Finset.mem_filter.mp hk).2]

lemma collect (θ : ℝ) (hn : n ∈ wideBand U) :
    exactWave P U ξ θ L a b n =
      ∑ m ∈ spectrumSet (P^7) U, ∑ h ∈ shifts P U L a b m, exactPair U ξ θ L a b h (m/h) n := by
  rw [exactWave, Finset.sum_congr rfl (fun h hh => H.row_products θ hn hh)]
  simp only [shifts,Finset.sum_filter]
  rw [Finset.sum_comm]

lemma spectral (θ : ℝ) (hd : Multiplicity P U D) :
    SpectralCoeff (P^7) (2*P^2*D) U (coeff P U ξ θ L a b) := by
  have hs (m : ℕ) (hm : m ∈ spectrumSet (P^7) U) :
      ∑ _h ∈ shifts P U L a b m, 2*unitSize P U m ≤
        2*P^2*D/((U:ℝ)*m)^((1:ℝ)/4) := by
    have hm0 : (0:ℝ) < m := by exact_mod_cast (spectrum_mem hm).1
    have hp := unitSize_pos H.ppos H.hu hm0
    have hu := H.upos
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (shifts_card hd hm) (by positivity)).trans_eq ?_
    unfold unitSize
    rw [fourth_real (mul_pos hu hm0)]
    ring
  constructor
  · intro m hm n hn
    unfold coeff
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum ?_).trans (hs m hm))
    intro h hh
    obtain ⟨hh1,hk1,_,he⟩ := parts hm hh
    have hm0 : (0:ℝ) < m := by exact_mod_cast (spectrum_mem hm).1
    exact (H.pair_size θ (band_mem H.hu hn).1 hh1 hk1 hm0 he).trans
      (by linarith [unitSize_pos H.ppos H.hu hm0])
  intro m hm
  unfold coeff
  simp_rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (fun n _ => norm_sum_le _ _)).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum ?_).trans (hs m hm)
  intro h hh
  obtain ⟨hh1,hk1,_,he⟩ := parts hm hh
  exact H.pair_change θ hh1 hk1 (by exact_mod_cast (spectrum_mem hm).1) he

lemma taylor_total (θ : ℝ) (hn : n ∈ wideBand U) (hd : Multiplicity P U D) (hd0 : 0 < D) :
    ‖exactWave P U ξ θ L a b n - radicalPoly ξ (P^7) U (coeff P U ξ θ L a b) n‖ ≤
      2*π*P^27*D/smoothWidth U := by
  rw [H.collect θ hn,radicalPoly,← Finset.sum_sub_distrib]
  have ht := tail_pos H.ppos H.hu
  refine (norm_sum_le ..).trans (le_trans (b := ∑ _m ∈ spectrumSet (P^7) U,
    D*tailSize P U) ?_ ?_)
  · refine Finset.sum_le_sum fun m hm => ?_
    rw [coeff,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine (norm_sum_le ..).trans (le_trans (b := ∑ _h ∈ shifts P U L a b m,tailSize P U) ?_ ?_)
    · refine Finset.sum_le_sum fun h hh => ?_
      obtain ⟨hh1,hk1,he,_⟩ := parts hm hh
      have hm' := H.pair_error θ hn hh1 hk1 (by rw [he]; exact (spectrum_mem hm).2)
      rwa [he] at hm'
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (shifts_card hd hm) ht.le
  have hp := H.ppos
  have hg := H.gpos
  have hr := radius_pos H.hu
  have hc : ((spectrumSet (P^7) U).card:ℝ) ≤ P^7*radius U := by
    rw [spectrumSet,Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  unfold tailSize
  field_simp

end Box
end Chan.Cubic.LogDiff
