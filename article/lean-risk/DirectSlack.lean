import PoleLoss
namespace Periodic.DirectSlack
noncomputable section
open Real
set_option maxHeartbeats 2500000

variable {v d b e x y : ℝ}

/-- The improved local step is for a large positive drop and a
preceding exponent gap of four. -/
theorem small (hb : 0 < b) (hm : b ≤ 1/16384) {z : ℝ} (hz : 0 ≤ z)
    (hs : z < (10/64)*b^4) (he : e^2 ≤ 2*√z+2*z) :
    √z ≤ b^2/2 ∧ e ≤ 0.90*b := by
  have h : √z ≤ 0.40*b^2 := by
    apply (sq_le_sq₀ (sqrt_nonneg z) (by positivity)).mp
    rw [sq_sqrt hz]
    linarith only [hs,pow_nonneg hb.le 4]
  constructor
  · linarith only [h,sq_nonneg b]
  by_contra! bad
  have b₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hm 2) (sq_nonneg b)
  linarith only [b₄,h,he,hs,sq_nonneg b,pow_le_pow_left₀ (by positivity) bad.le 2]

theorem lower (hb : 0 < b) (hm : b ≤ 1/16384) (hv : v ≤ (2.2/16)*b^4)
    (hz : 0 ≤ v+d) (he : 0 ≤ e) (harc : e^2 ≤ 2*√(v+d)+2*(v+d))
    (root : y*(1-e) ≤ e*(1-x)) (mid : 0.97^2*b ≤ y)
    (negative : √(v+d) ≤ b^2/2 → -0.002 ≤ x) :
    b^4/64 < d := by
  by_contra! bad
  have hs : v+d < (10/64)*b^4 := by
    linarith only [hv,bad,pow_pos hb 4]
  obtain ⟨h₁,h₂⟩ := small hb hm hz hs harc
  have g : 0.999 ≤ 1-e := by linarith only [h₂,hm]
  have h₃ := mul_le_mul mid g (by norm_num) (by
    linarith only [mid,hb] : 0 ≤ y)
  linarith only [h₃,root,h₂,hb,mul_le_mul_of_nonneg_left (negative h₁) he]

theorem endCases :
    (0.0003:ℝ)-4.3/2^14 > 1/2^15 ∧ (15:ℝ) < (127/128)*4^2 ∧
    (63:ℝ) < (127/128)*4^3 ∧ (254:ℝ) = (127/128)*4^4 := by
  norm_num

theorem propagate {m a : ℕ}
    (h : (a:ℝ)+2 ≤ (127/128)*4^m) :
    (4:ℝ)*a+4+2 ≤ (127/128)*4^(m+1) := by
  rw [pow_succ]
  linarith only [h]

#print axioms small
#print axioms lower
#print axioms endCases
#print axioms propagate
end
end Periodic.DirectSlack
