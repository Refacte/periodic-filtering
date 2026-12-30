import RatioCut
namespace Periodic.PoleDrop
noncomputable section
set_option maxHeartbeats 1600000
variable {b H S R T x : ℝ}

/-- The unpenalized hats at plateau give a one-step height estimate. -/
theorem height {m p u v t : ℝ} (hm : 0 < m) (hp : p ≤ 2*m)
    (hr : 0 ≤ v → u ≤ m) (hn : v < 0 → 0 < t)
    (hb : u ≤ m + p/2 + 2*v - t) : u ≤ 2*m := by
  rcases le_or_gt 0 v with h|h
  · linarith [hr h]
  · linarith [hn h]

theorem right (hb : 0 < b) (hu : b ≤ 0.30)
    (hS : 0 ≤ S) (hR : b*(1-b)^2*S ≤ 2)
    (hh : H ≤ b^4/1.95^2) : H*S ≤ 0.03 := by
  have he : 0.49*(b*S) ≤ 2 := by
    have h : 0.49 ≤ (1-b)^2 := by nlinarith [sq_nonneg (b-0.3)]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ b*S by positivity),hR]
  have h3 : b^3 ≤ 0.30^3 := by gcongr
  have h4 := mul_le_mul h3 he (show 0 ≤ 0.49*(b*S) by positivity)
      (show (0:ℝ) ≤ 0.30^3 by norm_num)
  have he' := (le_div_iff₀ (by norm_num : (0:ℝ) < 1.95^2)).mp hh
  linarith only [h4,mul_le_mul_of_nonneg_right he' hS]

/-- In the branch with no predecessor the same bound follows by taking
the nonnegative correction on the right for free. -/
theorem drop (hH : 0 ≤ H) (hh : H ≤ 0.0025)
    (hR : 0 ≤ R) (hT : R ≤ T) (hs : H*S ≤ 0.03)
    (hx : 0.91 ≤ x) (hl : x ≤ 0.51*(H*R)*(1+4*H*(H*T))) :
    30*S < T := by
  by_contra! ht
  have ha : H*T ≤ 0.9 := by linarith [mul_le_mul_of_nonneg_left ht hH]
  have hb : 0.51*(H*R) ≤ 0.459 := by linarith [mul_le_mul_of_nonneg_left hT hH]
  have hc : 1+4*H*(H*T) ≤ 1.009 := by
    have he : 0 ≤ H*T := mul_nonneg hH (hR.trans hT)
    linarith [mul_le_mul hh ha he (show (0:ℝ) ≤ 0.0025 by norm_num)]
  have hq : 0 ≤ T := hR.trans hT
  have he := mul_le_mul hb hc (show 0 ≤ 1+4*H*(H*T) by positivity)
    (show (0:ℝ) ≤ 0.459 by norm_num)
  linarith

theorem improved (hH : 0 ≤ H) (hh : H ≤ 0.0025)
    (hR : 0 ≤ R) (hT : R ≤ T) (hu : T ≤ 700)
    (hx : 0.91 ≤ x) (hl : x ≤ 0.51*(H*R)*(1+4*H*(H*T))) : False := by
  have ht := hR.trans hT
  have ha : H*T ≤ 1.75 := by linarith [mul_le_mul hh hu ht (by norm_num)]
  have hb : 0.51*(H*R) ≤ 0.8925 := by linarith [mul_le_mul_of_nonneg_left hT hH]
  have hc : 1+4*H*(H*T) ≤ 1.0175 := by
    have he : 0 ≤ H*T := by positivity
    linarith [mul_le_mul hh ha he (show (0:ℝ) ≤ 0.0025 by norm_num)]
  have he := mul_le_mul hb hc (show 0 ≤ 1+4*H*(H*T) by positivity)
    (show (0:ℝ) ≤ 0.8925 by norm_num)
  linarith

#print axioms height
#print axioms right
#print axioms drop
#print axioms improved
end
end Periodic.PoleDrop
