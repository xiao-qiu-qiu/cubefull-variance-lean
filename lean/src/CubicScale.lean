import CubicCount
import CubicMixed

/-! The power margin left by the trilinear estimate. -/

noncomputable section
open Real
namespace Chan.Cubic

/-- The large rectangles with both discrete and continuous contributions. -/
structure Large (T H B D : ℝ) : Prop where
  ht : H ≤ T
  hh : 1 ≤ H
  hb : 1/2 ≤ B
  hd : 1/2 ≤ D
  range : H^9 ≤ (T/H)^7
  lower : H^((3:ℝ)/4) * (T/H)^((1:ℝ)/105) ≤ B * D^2
  upper : period B D ≤ 16*T

def allowance (T H B D R : ℝ) : ℝ :=
  R * H^((3:ℝ)/4) * (B * D^2)^((1:ℝ)/3) / T

namespace Large
variable {T H B D R : ℝ} (h : Large T H B D)

include h

lemma hpos : 0 < H := zero_lt_one.trans_le h.hh
lemma tpos : 0 < T := h.hpos.trans_le h.ht
lemma bpos : 0 < B := by linarith [h.hb]
lemma dpos : 0 < D := by linarith [h.hd]
lemma ppos : 0 < period B D := period_pos h.bpos h.dpos
lemma joint : 1 ≤ T/H := (one_le_div h.hpos).mpr h.ht
lemma apos : 0 < T/period B D := div_pos h.tpos h.ppos
lemma amin : 1/16 ≤ T/period B D :=
  (le_div_iff₀ h.ppos).mpr (by linarith [h.upper])
lemma hlog : 9 * log H ≤ 7 * (log T - log H) := by
  have h1 := log_le_log (pow_pos h.hpos _) h.range
  rw [log_pow,log_pow,log_div h.tpos.ne' h.hpos.ne'] at h1
  norm_num at h1
  exact h1

lemma plog : log (period B D) = 4/3 * log B + 5/3 * log D := by
  have h1 := h.bpos
  have h2 := h.dpos
  rw [period,log_mul (by positivity) (by positivity),log_rpow h1,log_rpow h2]

lemma volume : B * D ≤ 32*T := by
  have hb := h.bpos
  have hd := h.dpos
  have ht := h.tpos
  have hb' := log_le_log (by norm_num) h.hb
  have hd' := log_le_log (by norm_num) h.hd
  have hq := log_le_log h.ppos h.upper
  rw [h.plog,log_mul (by norm_num) ht.ne',show (16:ℝ) = 2^4 by norm_num,log_pow] at hq
  rw [log_div (by norm_num) (by norm_num),log_one] at hb' hd'
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul hb.ne' hd.ne',
    log_mul (by norm_num) ht.ne',show (32:ℝ) = 2^5 by norm_num,log_pow]
  norm_num at hq ⊢
  linarith only [hb',hd',hq]

lemma rone (hr : T/H ≤ R) : 1 ≤ R := h.joint.trans hr
lemma rpos (hr : T/H ≤ R) : 0 < R := zero_lt_one.trans_le (h.rone hr)
lemma allow_pos (hr : T/H ≤ R) : 0 < allowance T H B D R := by
  have := h.rpos hr
  have := h.hpos
  have := h.tpos
  have := h.bpos
  have := h.dpos
  unfold allowance
  positivity

lemma allow_log (hr : T/H ≤ R) :
    log (allowance T H B D R) =
      log R + 3/4*log H + 1/3*(log B+2*log D) - log T := by
  have h1 := h.rpos hr
  have h2 := h.hpos
  have h3 := h.bpos
  have h4 := h.dpos
  rw [allowance,log_div (by positivity) h.tpos.ne',log_mul (by positivity) (by positivity),
    log_mul h1.ne' (by positivity),log_rpow h2,log_rpow (by positivity),
    log_mul h3.ne' (by positivity),log_pow]
  norm_num

lemma frequency (hr : T/H ≤ R) : log T - log H ≤ log R := by
  rw [← log_div h.tpos.ne' h.hpos.ne']
  exact log_le_log (div_pos h.tpos h.hpos) hr

lemma margin (hr : T/H ≤ R) :
    R^((1:ℝ)/315) ≤ allowance T H B D R := by
  have h1 := h.hpos
  have h2 := h.dpos
  have h3 := h.tpos
  have h4 := h.rpos hr
  have hl := log_le_log (by positivity) h.lower
  rw [log_mul (by positivity) (by positivity),log_rpow h1,log_rpow (by positivity),
    log_div h3.ne' h1.ne',log_mul h.bpos.ne' (by positivity),log_pow] at hl
  norm_num at hl
  rw [← log_le_log_iff (by positivity) (h.allow_pos hr),log_rpow h4,h.allow_log hr]
  linarith only [hl,h.frequency hr]

lemma allow_one (hr : T/H ≤ R) : 1 ≤ allowance T H B D R :=
  (one_le_rpow (h.rone hr) (by norm_num : (0:ℝ) ≤ 1/315)).trans (h.margin hr)

lemma first_size (hr : T/H ≤ R) :
    B * D^2 ≤ allowance T H B D R ^ 3 * R^((7:ℝ)/12) := by
  have h1 := h.bpos
  have h2 := h.dpos
  have h3 := h.allow_pos hr
  have h4 := h.rpos hr
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul h1.ne' (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,h.allow_log hr,log_rpow h4]
  norm_num
  linarith only [h.frequency hr,h.hlog]

lemma dual_size (hr : T/H ≤ R) :
    R/(T/period B D) * D ≤ allowance T H B D R ^ 4 := by
  have h1 := h.tpos
  have h2 := h.dpos
  have h3 := h.allow_pos hr
  have h4 := h.rpos hr
  have h5 := h.ppos
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) h2.ne',
    log_div h4.ne' h.apos.ne',log_div h1.ne' h5.ne',h.plog,log_pow,h.allow_log hr]
  norm_num
  linarith only [h.frequency hr]

lemma last_size (hr : T/H ≤ R) :
    D ≤ 16 * R * allowance T H B D R ^ ((71:ℝ)/72) := by
  have h1 := h.tpos
  have h2 := h.dpos
  have h3 := h.allow_pos hr
  have h4 := h.rpos hr
  have h5 := log_nonneg (h.rone hr)
  have h6 := log_nonneg (h.allow_one hr)
  have hb := log_le_log (by norm_num) h.hb
  rw [log_div (by norm_num) (by norm_num),log_one] at hb
  have hp := log_le_log h.ppos h.upper
  rw [h.plog,log_mul (by norm_num) h1.ne',show (16:ℝ) = 2^4 by norm_num,log_pow] at hp
  rw [← log_le_log_iff h2 (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) h4.ne',log_rpow h3,show (16:ℝ) = 2^4 by norm_num,log_pow]
  norm_num at hp ⊢
  rw [h.allow_log hr] at h6 ⊢
  linarith only [hb,hp,h5,h6,log_nonneg (by norm_num : (1:ℝ) ≤ 2),h.hlog,h.frequency hr]

lemma balance (hr : T/H ≤ R) :
    (T/period B D)/R * allowance T H B D R = H^((3:ℝ)/4) / (B*D) := by
  have h1 := h.tpos
  have h2 := h.dpos
  have h3 := h.allow_pos hr
  have h4 := h.rpos hr
  have h5 := h.ppos
  have h6 := h.hpos
  have h7 := h.bpos
  refine log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) ?_
  rw [log_mul (by positivity) h3.ne',log_div h.apos.ne' h4.ne',log_div h1.ne' h5.ne',
    h.plog,h.allow_log hr,log_div (by positivity) (by positivity),log_rpow h6,
    log_mul h7.ne' h2.ne']
  ring

end Large
end Chan.Cubic
