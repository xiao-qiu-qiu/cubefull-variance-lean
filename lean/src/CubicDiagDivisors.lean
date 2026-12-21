import CubicDiagGrid
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.Divisors

/-!
# A divisor-weighted grid limit

For an absolutely summable sequence a(h)/h, restricting the grid to the
multiples of h costs exactly the factor 1/h and changes the scale to S/h.
This gives absolute convergence before interchanging the two series.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Chan.Cubic.Diag

private def entry (S : ℝ) (a : ℕ → ℝ) (h b : ℕ) : ℝ :=
  if h ∈ b.divisors then a h * sample S b else 0

private lemma row_sum {S : ℝ} (hS : 0 < S) (a : ℕ → ℝ) (h : ℕ) :
    HasSum (entry S a h) (a h / h * mass (S / h)) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hnot (b : ℕ) : 0 ∉ b.divisors := fun hb => (Nat.pos_of_mem_divisors hb).false
    have hz : entry S a 0 = fun _ => 0 := funext fun b => ite_eq_right (hnot b)
    simp [hz]
  have hi : Function.Injective (fun n : ℕ => h * n) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hh he
  have hz (b : ℕ) (hb : b ∉ range (fun n : ℕ => h * n)) : entry S a h b = 0 := by
    apply ite_eq_right
    intro hd
    obtain ⟨n, hn⟩ := Nat.dvd_of_mem_divisors hd
    exact hb ⟨n, hn.symm⟩
  refine (hi.hasSum_iff hz).mp ?_
  refine ((hasSum_sample (show 0 < S / h by positivity)).mul_left (a h / h)).congr_fun ?_
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [entry, sample_zero]
  have hd : h ∈ (h * n).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.mul_pos hh hn).ne'⟩
  rw [Function.comp_apply, entry, ite_eq_left hd, sample_mul S hh]
  ring

private lemma row_bound {S : ℝ} (hS : 0 < S) (x : ℝ) (h : ℕ) :
    ‖x / h * mass (S / h)‖ ≤ |x / h| * ∫ v in Ioi 0, envelope v := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  rw [norm_mul, Real.norm_eq_abs (x / h)]
  exact mul_le_mul_of_nonneg_left (mass_bound (by positivity)) (abs_nonneg _)

private lemma entry_summable {S : ℝ} (hS : 0 < S) {a : ℕ → ℝ}
    (ha : Summable fun h : ℕ => a h / h) :
    Summable (Function.uncurry (entry S a)) := by
  have hs (h : ℕ) : HasSum (fun b => |entry S a h b|) (|a h / h| * mass (S / h)) := by
    rw [abs_div, Nat.abs_cast]
    apply (row_sum hS (fun h => |a h|) h).congr_fun
    intro b
    simp only [entry]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (sample_nonneg hS b)]
    · exact abs_zero
  apply Summable.of_abs
  refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
    ⟨fun h => (hs h).summable, ?_⟩
  apply (ha.abs.mul_right (∫ v in Ioi 0, envelope v)).of_norm_bounded
  intro h
  change ‖∑' b, |entry S a h b|‖ ≤ _
  rw [(hs h).tsum_eq, abs_div, Nat.abs_cast]
  simpa only [abs_div, abs_abs, Nat.abs_cast] using row_bound hS |a h| h

private lemma sum_divisors {S : ℝ} (hS : 0 < S) {a : ℕ → ℝ}
    (ha : Summable fun h : ℕ => a h / h) :
    (∑' b : ℕ, (∑ h ∈ b.divisors, a h) * sample S b) =
      ∑' h : ℕ, a h / h * mass (S / h) := by
  calc
    _ = ∑' b : ℕ, ∑' h : ℕ, entry S a h b := by
      apply tsum_congr
      intro b
      rw [Finset.sum_mul, tsum_eq_sum (s := b.divisors)
        (fun h hh => show entry S a h b = 0 from ite_eq_right hh)]
      exact Finset.sum_congr rfl fun h hh => (ite_eq_left hh).symm
    _ = ∑' h : ℕ, ∑' b : ℕ, entry S a h b := (entry_summable hS ha).tsum_comm
    _ = _ := tsum_congr fun h => (row_sum hS a h).tsum_eq

lemma divisor_limit {a : ℕ → ℝ} (ha : Summable fun h : ℕ => a h / h) :
    Tendsto (fun S => ∑' b : ℕ, (∑ h ∈ b.divisors, a h) * sample S b)
      atTop (𝓝 ((∑' h : ℕ, a h / h) * ∫ x in Ioi 0, kernel x)) := by
  have ht : Tendsto (fun S : ℝ => ∑' h : ℕ, a h / h * mass (S / h)) atTop
      (𝓝 (∑' h : ℕ, a h / h * ∫ x in Ioi 0, kernel x)) := by
    refine tendsto_tsum_of_dominated_convergence
      (ha.abs.mul_right (∫ x in Ioi 0, envelope x)) ?_ ?_
    · intro h
      rcases Nat.eq_zero_or_pos h with rfl | hh
      · simp
      have hdiv : Tendsto (fun S : ℝ => S / h) atTop atTop :=
        tendsto_id.atTop_div_const (by positivity)
      exact (mass_limit.comp hdiv).const_mul _
    · filter_upwards [eventually_gt_atTop 0] with S hS
      exact fun h => row_bound hS (a h) h
  rw [tsum_mul_right] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with S hS
  exact (sum_divisors hS ha).symm

end Chan.Cubic.Diag
