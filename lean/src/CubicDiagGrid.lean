import CubicDiagKernel
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# An untruncated grid on the positive half-line

At mesh 1/S, replace the kernel by its sample at the right endpoint of
each cell. The decreasing integrable envelope bounds every such grid.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Chan.Cubic.Diag

def sample (S : ℝ) (n : ℕ) : ℝ := kernel (n / S) / S

lemma sample_zero (S : ℝ) : sample S 0 = 0 := by simp [sample, kernel_zero]

lemma sample_nonneg {S : ℝ} (hS : 0 < S) (n : ℕ) : 0 ≤ sample S n :=
  div_nonneg (kernel_nonneg _) hS.le

lemma sample_mul (S : ℝ) {h : ℕ} (hh : 0 < h) (n : ℕ) :
    sample S (h * n) = sample (S / h) n / h := by
  have hh' : 0 < (h : ℝ) := by positivity
  rw [sample, sample, Nat.cast_mul, ← div_mul_eq_div_div, div_mul_cancel₀ _ hh'.ne',
    div_div_eq_mul_div, mul_comm (n : ℝ)]

private def grid (S x : ℝ) : ℝ := kernel ((⌈x * S⌉₊ : ℝ) / S)

def mass (S : ℝ) : ℝ := ∫ x in Ioi 0, grid S x

private lemma grid_measurable (S : ℝ) : Measurable (grid S) := by
  have hceil : Monotone (fun x : ℝ => (⌈x⌉₊ : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (Nat.ceil_mono h)
  have hc : Measurable (fun x : ℝ => (⌈x*S⌉₊ : ℝ)) :=
    hceil.measurable.comp (measurable_id.mul_const S)
  exact kernel_measurable.comp (hc.div_const S)

private lemma grid_bound {S : ℝ} (hS : 0 < S) :
    ∀ᵐ x ∂volume.restrict (Ioi 0), ‖grid S x‖ ≤ envelope x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [grid, Real.norm_of_nonneg (kernel_nonneg _)]
  exact kernel_le_envelope hx ((le_div_iff₀ hS).mpr (Nat.le_ceil _))

lemma mass_bound {S : ℝ} (hS : 0 < S) :
    ‖mass S‖ ≤ ∫ x in Ioi 0, envelope x :=
  norm_integral_le_of_norm_le envelope_integrable (grid_bound hS)

private def cell (S : ℝ) (n : ℕ) : Set ℝ :=
  Ioc ((↑(n-1) : ℝ) / S) ((n : ℝ) / S)

private lemma mem_cell {S x : ℝ} (hS : 0 < S) (n : ℕ) :
    x ∈ cell S n ↔ 0 < x ∧ ⌈x * S⌉₊ = n := by
  constructor
  · intro h
    have hx : 0 < x := lt_of_le_of_lt (by positivity) h.1
    have hn : n ≠ 0 := by
      intro he
      subst n
      simp [cell] at h
    exact ⟨hx, (Nat.ceil_eq_iff hn).mpr
      ⟨(div_lt_iff₀ hS).mp h.1, (le_div_iff₀ hS).mp h.2⟩⟩
  · rintro ⟨hx, rfl⟩
    have hn := Nat.ceil_pos.mpr (mul_pos hx hS)
    rw [cell, mem_Ioc, div_lt_iff₀ hS, le_div_iff₀ hS, ← Nat.ceil_eq_iff hn.ne']

private lemma integral_cell {S : ℝ} (hS : 0 < S) (n : ℕ) :
    (∫ x in cell S n, grid S x) = sample S n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cell, sample_zero]
  have he (x : ℝ) (hx : x ∈ cell S n) : grid S x = kernel (n / S) := by
    rw [grid, ((mem_cell hS n).mp hx).2]
  rw [setIntegral_congr_fun (show MeasurableSet (cell S n) from measurableSet_Ioc)
    (g := fun _ => kernel (n / S)) (fun _ hx => he _ hx), setIntegral_const, cell,
    Real.volume_real_Ioc_of_le
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hS.le),
    smul_eq_mul, Nat.cast_sub hn, Nat.cast_one, sample]
  ring

lemma hasSum_sample {S : ℝ} (hS : 0 < S) : HasSum (sample S) (mass S) := by
  have hu : ⋃ n, cell S n = Ioi 0 := by
    ext x
    simp only [mem_iUnion, mem_cell hS, mem_Ioi]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨_, hx, rfl⟩⟩
  have hd : Pairwise (fun i j => Disjoint (cell S i) (cell S j)) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hi hj =>
      h (((mem_cell hS i).mp hi).2.symm.trans ((mem_cell hS j).mp hj).2)
  have hi : IntegrableOn (grid S) (⋃ n, cell S n) := by
    rw [hu]
    exact envelope_integrable.mono' (grid_measurable S).aestronglyMeasurable (grid_bound hS)
  have hs := hasSum_integral_iUnion (s := cell S) (fun _ => measurableSet_Ioc) hd hi
  simpa only [hu, integral_cell hS, mass] using hs

private lemma grid_pointwise {x : ℝ} (hx : 0 < x) :
    Tendsto (fun S => grid S x) atTop (𝓝 (kernel x)) := by
  have hy : Tendsto (fun S : ℝ => (⌈x*S⌉₊ : ℝ) / S) atTop (𝓝 x) := by
    have hup : Tendsto (fun S : ℝ => x + S⁻¹) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add tendsto_inv_atTop_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with S hS
      exact (le_div_iff₀ hS).mpr (Nat.le_ceil _)
    · filter_upwards [eventually_gt_atTop 0] with S hS
      apply (div_le_iff₀ hS).mpr
      rw [add_mul, inv_mul_cancel₀ hS.ne']
      exact (Nat.ceil_lt_add_one (mul_pos hx hS).le).le
  exact (kernel_continuousAt hx).tendsto.comp hy

lemma mass_limit : Tendsto mass atTop (𝓝 (∫ x in Ioi 0, kernel x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (F := grid)
    envelope (Eventually.of_forall fun S => (grid_measurable S).aestronglyMeasurable)
    ?_ envelope_integrable ?_
  · filter_upwards [eventually_gt_atTop 0] with S hS
    exact grid_bound hS
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact grid_pointwise hx

end Chan.Cubic.Diag
