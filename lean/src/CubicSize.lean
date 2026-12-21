import CubicSmallDefs
import CubicCut
import CubicCount
import CubicScale

/-! Comparing powers of the height and the length uniformly down to H = 1. -/

noncomputable section
open Real
namespace Chan.Cubic
namespace Short

variable {T H B D : ℝ} (s : Short T H)

include s

lemma hpos : 0 < H := zero_lt_one.trans_le s.hh

lemma tpos : 0 < T := s.hpos.trans_le s.ht

lemma joint : 1 ≤ T/H := (one_le_div s.hpos).mpr s.ht

lemma jpos : 0 < T/H := zero_lt_one.trans_le s.joint

lemma hlog : 9 * log H ≤ 7 * log (T/H) := by
  have h := log_le_log (pow_pos s.hpos _) s.range
  rw [log_pow,log_pow] at h
  norm_num at h
  exact h

lemma tlog : log T = log H + log (T/H) := by
  rw [log_div s.tpos.ne' s.hpos.ne']
  ring

lemma log_large : log T ≤ 2*log (T/H) := by
  linarith only [s.hlog,s.tlog,log_nonneg s.joint]

lemma tail_sq :
    (H / T^((1:ℝ)/3))^2 ≤ H^((3:ℝ)/4) / (T/H)^((1:ℝ)/100000) := by
  have hh := s.hpos
  have ht := s.tpos
  have hj := s.jpos
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_div hh.ne' (by positivity),
    log_div (by positivity) (by positivity),log_rpow ht,log_rpow hh,log_rpow hj]
  norm_num
  linarith only [s.hlog,s.tlog,log_nonneg s.joint]

lemma mean_sq {t : ℝ} (ht : T ≤ t) (hb : 1/2 ≤ B) (hd : 1/2 ≤ D)
    (h : B * D^2 ≤ H^((3:ℝ)/4) * (T/H)^((1:ℝ)/100)) :
    ((H/t)*B*D)^2 ≤ 4 * (H^((3:ℝ)/4) / (T/H)^((1:ℝ)/100000)) := by
  have ht' := s.tpos
  have ht0 := ht'.trans_le ht
  have hh := s.hpos
  have hj := s.jpos
  have hb' : 0 < B := by linarith
  have hd' : 0 < D := by linarith
  have hbd : B*D ≤ 2*(H^((3:ℝ)/4)*(T/H)^((1:ℝ)/100)) := by
    linarith only [h,mul_le_mul_of_nonneg_left hd (mul_pos hb' hd').le]
  rw [mul_assoc (H/t)]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (div_le_div_of_nonneg_left hh.le ht' ht) hbd (by positivity)
      (by positivity)) 2).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_div hh.ne' (by positivity),
    log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_div (by positivity) (by positivity),
    log_rpow hh,log_rpow hj,log_rpow hj,show (4:ℝ) = 2^2 by norm_num,log_pow]
  norm_num
  linarith only [s.hlog,s.tlog,log_nonneg s.joint]

lemma far_scale (hb : 1/2 ≤ B) (hd : 1/2 ≤ D) (h : 16*T < period B D) :
    H / period B D * sqrt D * (B*D)^((1:ℝ)/2+1/100) ≤ H / T^((1:ℝ)/3) := by
  have hh := s.hpos
  have ht := s.tpos
  have hb' : 0 < B := by linarith
  have hd' : 0 < D := by linarith
  have hp := period_pos hb' hd'
  have h1 := log_le_log (by positivity) h.le
  have h2 := log_le_log (by norm_num) hb
  have h3 := log_le_log (by norm_num) hd
  have he : log (period B D) = 4/3*log B+5/3*log D := by
    rw [period,log_mul (by positivity) (by positivity),log_rpow hb',log_rpow hd']
  rw [log_mul (by norm_num) ht.ne',he,show (16:ℝ) = 2^4 by norm_num,log_pow] at h1
  rw [log_div (by norm_num) (by norm_num),log_one] at h2 h3
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div hh.ne' hp.ne',log_sqrt hd'.le,log_rpow (by positivity),log_mul hb'.ne' hd'.ne',
    log_div hh.ne' (by positivity),log_rpow ht,he]
  norm_num at h1 ⊢
  linarith only [h1,h2,h3,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

end Short
end Chan.Cubic
