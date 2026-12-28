import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Filter118.Radius
theorem large (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hj : x ≤ 1/2450) (hr : a ≤ 1/16384) :
    (1 + 5 * (1.03*x+a) + 1.1*(3*a+0.01*x))/(1-1.1*(28*a+0.04*x))
    ≤ 1+6*x+40*a := by
  have h : 0.998 ≤ 1-1.1*(28*a+0.04*x) := by linarith
  apply (div_le_iff₀ (by linarith : 0 < 1-1.1*(28*a+0.04*x))).2
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 6*x+40*a)]

theorem moving (x : ℝ) (hx : 0 ≤ x) (hj : x ≤ 1/2450) :
    (1+66*x)*(1+x)^229 ≤ (1-10*x)*(1+x)^320 := by
  have hb : 1+91*x ≤ (1+x)^91 := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ x by linarith) 91
    norm_num at h
    linarith
  have h : 1+66*x ≤ (1-10*x)*(1+x)^91 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1-10*x))
    nlinarith
  rw [show 320 = 91 + (229:ℕ) by decide,pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem fixed (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hj : x ≤ 1/2450) :
    1+6*x+40*a ≤ (1-x/2)*(1+x)^7*Real.exp (41*a) := by
  have hb : 1+7*x ≤ (1+x)^7 := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ x by linarith) 7
    norm_num at h
    linarith
  have h : 1+6*x ≤ (1-x/2)*(1+x)^7 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1-x/2))
    nlinarith
  exact le_trans (by nlinarith : 1+6*x+40*a ≤ (1+6*x)*(41*a+1))
    (mul_le_mul h (Real.add_one_le_exp _) (by positivity) (by linarith))
#print axioms large
#print axioms moving
#print axioms fixed
end Filter118.Radius
