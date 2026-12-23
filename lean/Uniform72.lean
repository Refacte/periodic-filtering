import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform estimates for geometric tail corrections. -/
noncomputable section
namespace Filter72
open Real
set_option maxHeartbeats 1400000

def jump (z : ℝ) : ℝ :=
  exp (-z/12) * (1 - exp (-z/2))^2 * (5*exp (-z/2)-1) / (2*z)

theorem envelope (x : ℝ) : x * exp (-x) ≤ 2 / 5 := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (x-1)) (exp_pos (-x)).le
  rw [← exp_add, show x-1 + -x = -1 by ring, exp_neg (1:ℝ)] at h
  have u : (exp 1)⁻¹ ≤ 2 / 5 := by
    rw [inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  linarith

theorem jumpUpper {z c : ℝ} (hz : c ≤ z) (hc : 3 ≤ c)
    (h : exp (-c/2) = 1/5) :
    0 ≤ -jump z ∧ -jump z ≤ (z-c) / 12 := by
  have hp : 0 < z := by linarith
  have le : exp (-z/2) ≤ 1/5 := by rw [← h, exp_le_exp]; linarith
  have H : 1 - 5*exp (-z/2) ≤ (z-c)/2 := by
    have e : exp (-z/2) = 1/5 * exp (-(z-c)/2) := by
      rw [← h, ← exp_add]; congr 1; ring
    rw [e]
    linarith [add_one_le_exp (-(z-c)/2)]
  have r : (1-exp (-z/2))^2 ≤ 1 := by
    nlinarith [exp_pos (-z/2)]
  have g : exp (-z/12) * (1-exp (-z/2))^2 ≤ 1 := by
    have he : exp (-z/12) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg (1-exp (-z/2)))]
  unfold jump
  rw [← neg_div, ← mul_neg, neg_sub]
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < 2*z)]
  nlinarith [mul_le_mul_of_nonneg_right g (show 0 ≤ 1-5*exp (-z/2) by linarith),
    mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z-3 by linarith)]

theorem geometricCost {z c N : ℝ} (hN : 0 < N) (hz : 0 < z) (hc : 3 ≤ c)
    (h : exp (-c/2) = 1/5) :
    exp (-(N*z)) * max (-jump z) 0 / (1 - exp (-z)) ≤ exp (-(N*c)) / (24*N) := by
  by_cases ht : c ≤ z
  · obtain ⟨u,v⟩ := jumpUpper ht hc h
    rw [max_eq_left u]
    have he : exp (-z) ≤ 1/25 := by
      have he' : exp (-c) = 1/25 := by
        rw [show -c = -c/2 + -c/2 by ring, exp_add, h]; norm_num
      rw [← he', exp_le_exp]; linarith
    have hi : exp (-(N*z)) * (-jump z) * (24*N) ≤ exp (-(N*c)) * (4/5) := by
      rw [show -(N*z) = -(N*c) + -(N*(z-c)) by ring, exp_add]
      have r := mul_le_mul_of_nonneg_right v
        (show 0 ≤ 24*N*exp (-(N*(z-c))) by positivity)
      have k : exp (-(N*(z-c))) * (-jump z) * (24*N) ≤ 4/5 := by
        linarith [envelope (N*(z-c))]
      linarith [mul_le_mul_of_nonneg_left k (exp_pos (-(N*c))).le]
    rw [div_le_div_iff₀ (by linarith : 0 < 1-exp (-z)) (by positivity : 0 < 24*N)]
    exact hi.trans (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le)
  · have he : 1/5 ≤ exp (-z/2) := by rw [← h, exp_le_exp]; linarith
    have hj : 0 ≤ jump z := by
      unfold jump
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    rw [max_eq_right (neg_nonpos.mpr hj), mul_zero, zero_div]
    positivity

theorem spliceEstimate {r c L : ℝ} (hc : 1 ≤ c) (hr : c ≤ r) (hL : 0 < L) :
    exp (-(r*L)) * (r-c) / (c*r^2) ≤ exp (-(c*L)) * 2 / (5*L) := by
  have h : 1 ≤ c*r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg r)]
  rw [div_le_div_iff₀ (by linarith : 0 < c*r^2) (by positivity : 0 < 5*L)]
  have hs := mul_le_mul_of_nonneg_left h (show 0 ≤ exp (-(c*L)) * 2 by positivity)
  rw [show -(r*L) = -(c*L) + -((r-c)*L) by ring, exp_add]
  linarith [mul_le_mul_of_nonneg_left (envelope ((r-c)*L)) (exp_pos (-(c*L))).le]

#print axioms envelope
#print axioms jumpUpper
#print axioms geometricCost
#print axioms spliceEstimate
end Filter72
