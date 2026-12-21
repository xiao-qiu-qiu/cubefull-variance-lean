import CubicMomentDefs

/-!
# A trilinear estimate by pointwise interpolation

Each factor has three moment tests. The last test uses the cheaper of the
second and sixth powers at that point. A third power is available on the
five-power coordinate as well. This reduces the estimate to seven elementary
linear inequalities on logarithms. No lower cutoff on a nonzero level is used.
-/

noncomputable section
open Real
namespace Chan.Cubic

private structure Tests (r w x u : ℝ) : Prop where
  two : 2*u ≤ w
  four : 4*u ≤ w + 6/11*r
  either : r + 2*u ≤ w + 2*x ∨ 6*u ≤ w + 2*x

set_option maxHeartbeats 800000 in
private theorem seven_cases {r g w x y z u v t : ℝ}
    (hr : 0 ≤ r) (hg : 0 ≤ g) (hx : x ≤ 3*g + 7/12*r - 2*y)
    (hz : z ≤ 4*g - y)
    (hu : Tests r w x u) (hv : Tests r w y v) (ht : Tests r w z t)
    (h3 : 3*v ≤ w + max 0 (3*y-r)) :
    u+v+t ≤ w + 71/72*g := by
  rcases hv.either with B|B
  · rcases hu.either with A|A
    · linarith only [A,B,hu.two,hu.four,hv.four,ht.four,hx,hr,hg]
    · linarith only [A,B,hu.two,hv.two,ht.two,hv.four,ht.four,hx,hr,hg]
  · rcases ht.either with C|C
    · rcases hu.either with A|A
      · linarith only [A,B,C,hu.two,ht.two,ht.four,hx,hz,hr,hg]
      · linarith only [A,B,C,hu.two,ht.two,hu.four,ht.four,hx,hz,hr,hg]
    · rcases le_total (3*y-r) 0 with h|h
      · rw [max_eq_left h,add_zero] at h3
        linarith only [B,C,hu.two,ht.two,h3,hz,hg]
      · rw [max_eq_right h] at h3
        rcases hu.either with A|A
        · linarith only [A,B,C,hu.two,ht.two,ht.four,h3,hx,hz,hr,hg]
        · linarith only [A,B,hu.two,hv.two,ht.two,h3,hx,hg]

def tests (R N x : ℝ) : ℝ :=
  x^2 + x^4 / R^((6:ℝ)/11) + clipCost R x / N^2

theorem tests_nonneg {R : ℝ} (hr : 0 < R) (N x : ℝ) : 0 ≤ tests R N x := by
  unfold tests clipCost
  positivity

private lemma tests_log {R N u W : ℝ} (hr : 0 < R) (hn : 0 < N) (hu : 0 < u)
    (hw : 0 < W) (h : tests R N u ≤ W) : Tests (log R) (log W) (log N) (log u) := by
  have hs : 0 ≤ u^4 / R^((6:ℝ)/11) := by positivity
  have he : 0 ≤ clipCost R u / N^2 := by unfold clipCost; positivity
  unfold tests at h
  constructor
  · have hb := log_le_log (by positivity) (by linarith only [h,hs,he] : u^2 ≤ W)
    rw [log_pow] at hb
    norm_num at hb
    exact hb
  · have hb := log_le_log (by positivity)
      ((div_le_iff₀ (by positivity)).mp
        (by linarith only [h,he,sq_nonneg u] : u^4 / R^((6:ℝ)/11) ≤ W))
    rw [log_pow,log_mul hw.ne' (by positivity),log_rpow hr] at hb
    norm_num at hb
    exact hb
  · have h' : clipCost R u ≤ W * N^2 :=
      (div_le_iff₀ (by positivity)).mp (by linarith only [h,hs,sq_nonneg u])
    rcases min_le_iff.mp h' with hm|hm
    · have hb := log_le_log (by positivity) hm
      rw [log_mul hr.ne' (by positivity),log_mul hw.ne' (by positivity),log_pow,log_pow] at hb
      norm_num at hb
      exact Or.inl hb
    · have hb := log_le_log (by positivity) hm
      rw [log_mul hw.ne' (by positivity),log_pow,log_pow] at hb
      norm_num at hb
      exact Or.inr hb

def momentMajorant (R B D N u v t : ℝ) : ℝ :=
  1 + tests R B u + tests R D v + tests R N t + v^3 / max 1 (D^3/R)

theorem mixed_point {R G B D N : ℝ} (hr : 1 ≤ R) (hg : 1 ≤ G) (hb : 0 < B)
    (hd : 0 < D) (hn : 0 < N) (hx : B * D^2 ≤ G^3 * R^((7:ℝ)/12)) (hz : N * D ≤ G^4)
    {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    u*v*t ≤ momentMajorant R B D N u v t * G^((71:ℝ)/72) := by
  let W := momentMajorant R B D N u v t
  have hr' := zero_lt_one.trans_le hr
  have hg' := zero_lt_one.trans_le hg
  have h1 := tests_nonneg hr' B u
  have h2 := tests_nonneg hr' D v
  have h4 := tests_nonneg hr' N t
  have h5 : 0 ≤ v^3 / max 1 (D^3/R) := by positivity
  have he : W = 1 + tests R B u + tests R D v + tests R N t + v^3 / max 1 (D^3/R) := rfl
  have hw : 0 < W := by linarith only [he,h1,h2,h4,h5]
  change u*v*t ≤ W * G^((71:ℝ)/72)
  rcases (mul_nonneg (mul_nonneg hu hv) ht).eq_or_lt with h|h
  · rw [← h]; positivity
  have hu' : 0 < u := lt_of_le_of_ne hu (by rintro h'; rw [← h',zero_mul,zero_mul] at h; exact h.false)
  have hv' : 0 < v := lt_of_le_of_ne hv (by rintro h'; rw [← h',mul_zero,zero_mul] at h; exact h.false)
  have ht' : 0 < t := lt_of_le_of_ne ht (by rintro h'; rw [← h',mul_zero] at h; exact h.false)
  have hx' := log_le_log (by positivity) hx
  rw [log_mul hb.ne' (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_rpow hr'] at hx'
  have hz' := log_le_log (by positivity) hz
  rw [log_mul hn.ne' hd.ne',log_pow] at hz'
  have e3 : v^3 / max 1 (D^3/R) ≤ W := by linarith only [he,h1,h2,h4]
  have h3 := log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mp e3)
  rw [log_pow,log_mul hw.ne' (by positivity)] at h3
  have hmax : log (max 1 (D^3/R)) = max 0 (3*log D-log R) := by
    have el : log (D^3/R) = 3*log D - log R := by
      rw [log_div (by positivity) hr'.ne',log_pow]
      norm_num
    rcases le_total 1 (D^3/R) with hi|hi
    · rw [max_eq_right hi,el,max_eq_right (el ▸ log_nonneg hi)]
    · rw [max_eq_left hi,log_one,max_eq_left (el ▸ log_nonpos (by positivity) hi)]
  rw [hmax] at h3
  norm_num at hx' hz' h3
  rw [← log_le_log_iff h (by positivity),log_mul (by positivity) ht'.ne',
    log_mul hu'.ne' hv'.ne',log_mul hw.ne' (by positivity), log_rpow hg']
  exact seven_cases (log_nonneg hr) (log_nonneg hg) (by linarith only [hx'])
    (by linarith only [hz'])
    (tests_log hr' hb hu' hw (by linarith only [he,h2,h4,h5]))
    (tests_log hr' hd hv' hw (by linarith only [he,h1,h4,h5]))
    (tests_log hr' hn ht' hw (by linarith only [he,h1,h2,h5])) h3

end Chan.Cubic
