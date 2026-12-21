import CubicPartition
import CubicSize

/-! The small boxes and the union on which all cross terms are retained. -/

noncomputable section
open Finset Real
namespace Chan.Cubic

def isSmall (T H B D : ℝ) : Prop :=
  B * D^2 ≤ H^((3:ℝ)/4) * (T/H)^((1:ℝ)/105)

instance (T H B D : ℝ) : Decidable (isSmall T H B D) := by unfold isSmall; infer_instance

def inCore (T H : ℝ) (j : Base) : Prop :=
  isSmall T H (width j.1) (width j.2) ∧ width j.2 ≤ (T/H)^((1:ℝ)/50)

instance (T H : ℝ) (j : Base) : Decidable (inCore T H j) := by unfold inCore; infer_instance

def mainSet (T H : ℝ) (n : ℕ) : Finset Base :=
  ((grid n).filter (inCore T H)).biUnion blockSet

def rest (T H : ℝ) (j : Base) (t : ℝ) : ℝ :=
  residual H (width j.1) (width j.2) t -
    (if inCore T H j then part H (blockSet j) t else 0)

theorem rest_sum (T H t : ℝ) (n : ℕ) :
    mainCut (2^n) H t - part H (mainSet T H n) t = ∑ j ∈ grid n, rest T H j t := by
  unfold mainSet rest
  rw [cut_split,sum_sub_distrib]
  unfold part
  rw [grouped_sum,sum_filter]


def Room (T H : ℝ) : Prop :=
  4 * (T/H)^((1:ℝ)/105) ≤ (T/H)^((1:ℝ)/100)

namespace Short
variable {T H B D : ℝ} (s : Short T H) (r : Room T H)
include s r

lemma small_size (hb : 1/2 ≤ B) (hd : 1/2 ≤ D) (hl : isSmall T H B D) :
    B ≤ H^((3:ℝ)/4) * (T/H)^((1:ℝ)/100) ∧
    B * D^2 ≤ H^((3:ℝ)/4) * (T/H)^((1:ℝ)/100) := by
  have hh := s.hpos
  have hb0 : 0 < B := by linarith
  have hm := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ H^((3:ℝ)/4))
  have hd0 : (1:ℝ)/4 ≤ D^2 := by nlinarith
  unfold isSmall at hl
  constructor <;> linarith only [hm,hl,mul_le_mul_of_nonneg_left hd0 hb0.le,
    mul_nonneg hb0.le (sq_nonneg D)]

lemma small_period (hb : 1/2 ≤ B) (hd : 1/2 ≤ D) (hl : isSmall T H B D) :
    period B D ≤ H * (T/H)^((1:ℝ)/75) := by
  have hh := s.hpos
  have hj := s.jpos
  have hb0 : 0 < B := by linarith
  have hd0 : 0 < D := by linarith
  obtain ⟨h1,h2⟩ := s.small_size r hb hd hl
  have he := log_le_log (mul_pos hb0 (sq_pos_of_pos hd0)) h2
  have he' := log_le_log hb0 h1
  rw [log_mul hb0.ne' (by positivity),log_pow] at he
  rw [log_mul (by positivity) (by positivity),log_rpow hh,log_rpow hj] at he he'
  rw [← log_le_log_iff (period_pos hb0 hd0) (by positivity),
    log_mul hh.ne' (by positivity),log_rpow hj,
    period,log_mul (by positivity) (by positivity),log_rpow hb0,log_rpow hd0]
  norm_num at he
  linarith only [he,he']

lemma box_period (hb : 1/2 ≤ B) (hd : 1/2 ≤ D) (hl : isSmall T H B D)
    {i : Base} (hi : i ∈ box B D) : base i ≤ maxBase T H := by
  obtain ⟨_,hb',_,hd',_⟩ := mem_box.mp hi
  have hb0 : 0 < B := by linarith
  have hd0 : 0 < D := by linarith
  have hz := period_mono (Nat.cast_nonneg i.1) (Nat.cast_nonneg i.2) hb' hd'
  rw [period_double hb0.le hd0.le] at hz
  exact hz.trans (by unfold maxBase; linarith [s.small_period r hb hd hl])

lemma dominant (n : ℕ) : Dominant T H (mainSet T H n) := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
  obtain ⟨hl,hc⟩ := (mem_filter.mp hj).2
  obtain ⟨_,hb',_,hd',hg⟩ := mem_box.mp hij
  have hb := width_min j.1
  have hd := width_min j.2
  exact ⟨hg,s.box_period r hb hd hl hij,hb'.trans (by
    linarith only [(s.small_size r hb hd hl).1]),hd'.trans (by linarith only [hc])⟩

lemma minor_of_high (hb : 1/2 ≤ B) (hd : 1/2 ≤ D) (hl : isSmall T H B D)
    (hc : (T/H)^((1:ℝ)/50) < D) : Minor T H (box B D) := by
  have hh := s.hpos
  have hj := s.jpos
  have hb0 : 0 < B := by linarith
  have hd0 : 0 < D := by linarith
  refine ⟨2*B,2*D,by linarith,by linarith,?_,?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hc.le (mul_pos hb0 hd0).le
    have hbd := (s.small_size r hb hd hl).2
    rw [show B*D*D = B*D^2 by ring] at h1
    have h2 := h1.trans hbd
    rw [show (1:ℝ)/50 = 1/100+1/100 by norm_num,Real.rpow_add hj,← mul_assoc] at h2
    have h3 := (mul_le_mul_iff_left₀ (by positivity : 0 < (T/H)^((1:ℝ)/100))).mp h2
    rw [le_div_iff₀ (by positivity)]
    linarith only [h3]
  · intro i hi
    obtain ⟨_,h1,_,h2,hg⟩ := mem_box.mp hi
    exact ⟨hg,s.box_period r hb hd hl hi,h1,h2⟩

end Short
end Chan.Cubic
