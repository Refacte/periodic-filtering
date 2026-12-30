import PeakBase
namespace Periodic.PeakLow
noncomputable section
open Real PeakBase
set_option maxHeartbeats 2200000

variable {u e t L Q v x y z w c : ℝ}

/-- Keep the earlier endpoint term even if x is very negative. -/
theorem previous (hv : 0 < v) (hq : 0 ≤ Q) (_hx : x < 0) (hy : 0 ≤ y)
    (before : w-v*Q+((1-v)/v)*(-x) ≤ z) (after : z ≤ w+Q/2+2*x-y) :
    -x ≤ v*Q := by
  have j : ((1-v)/v)*(-x) ≤ v*Q+Q/2+2*x := by linarith only [before,after,hy]
  rw [div_mul_eq_mul_div,div_le_iff₀ hv] at j
  by_contra! hn
  have k := mul_lt_mul_of_pos_left hn hv
  linarith only [j,k,hn,mul_nonneg hv.le hq]

theorem close (hu : 0 < u) (hs : u ≤ 1/16384) (hl : 0 < L) (g : L*u ≤ 0.015)
    (hv : 0 ≤ v) (he : v ≤ u^2/4) (hq : Q ≤ 9*L^2) :
    v ≤ 1/L ∧ v*Q ≤ 0.002 := by
  constructor
  · rw [le_div_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_right he hl.le,mul_le_mul_of_nonneg_left g hu.le,hs]
  · have w := pow_le_pow_left₀ (mul_nonneg hl.le hu.le) g 2
    rw [mul_pow] at w
    linarith only [w,mul_le_mul_of_nonneg_left hq hv,mul_le_mul_of_nonneg_right he (sq_nonneg L)]

theorem conflict (hu : 0 < u) (hs : u ≤ 1/16384) (he : 0 ≤ e) (he' : e < 0.66*u)
    (hx : -x ≤ 0.002) (h : y*(1-e) ≤ e*(1-x)) (hy : 0.67*u ≤ y) : False := by
  have a : 0.999 ≤ 1-e := by linarith only [hs,he']
  have b := mul_le_mul hy a (show 0 ≤ 0.999 by norm_num) (by linarith only [hu,hy])
  have g := mul_le_mul_of_nonneg_left hx he
  linarith only [h,b,g,he',hu]

theorem flat (hu : 0.827 ≤ t) (he : e ≤ 0.16)
    (hs : u ≤ 1.01) (hx : 1.98*t*(1-e)/2 ≤ y) : 0.67*u ≤ y := by
  have h := mul_le_mul_of_nonneg_left (show 0.84 ≤ 1-e by linarith) (show 0 ≤ t by linarith)
  linarith only [hu,hs,hx,h]

theorem midpoint (hu : 0.97*u ≤ c) (hc : 0 ≤ c)
    (hm : 0.98*c ≤ y+z) (hz : z ≤ 2*w) (hw : w ≤ c/64) :
    0.67*u ≤ y := by linarith only [hu,hc,hm,hz,hw]

#print axioms previous
#print axioms close
#print axioms conflict
#print axioms flat
#print axioms midpoint
end
end Periodic.PeakLow
