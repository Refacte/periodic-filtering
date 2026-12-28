import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Filter121.Convex
-- Arbitrarily spaced abscissae. A perturbation at each site has an independent bound.
theorem perturb (a b m e u v w x y z : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (budget : 4*e < m*a*b)
    (chord : (a+b)*(v + m*a*b/2) ≤ b*u+a*w)
    (hx : |x-u| ≤ e) (hy : |y-v| ≤ e) (hz : |z-w| ≤ e) :
    (a+b)*y < b*x+a*z := by
  rw [abs_le] at hx hy hz
  linarith [mul_lt_mul_of_pos_left budget (add_pos ha hb),
    mul_le_mul_of_nonneg_left hx.left hb.le,
    mul_le_mul_of_nonneg_left hy.right (add_pos ha hb).le,
    mul_le_mul_of_nonneg_left hz.left ha.le]

theorem inside (a b x y z t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (chord : (a+b)*y < b*x+a*z) (hx : x ≤ t) (hz : z ≤ t) : y < t := by
  apply lt_of_mul_lt_mul_left _ (add_pos ha hb).le
  linarith [mul_le_mul_of_nonneg_left hx hb.le, mul_le_mul_of_nonneg_left hz ha.le]

theorem outside (a b x y z t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (chord : (a+b)*y < b*x+a*z) (hy : t ≤ y) (hz : z ≤ t) : t < x := by
  apply lt_of_mul_lt_mul_left _ hb.le
  linarith [mul_le_mul_of_nonneg_left hy (add_pos ha hb).le, mul_le_mul_of_nonneg_left hz ha.le]

#print axioms perturb
#print axioms inside
#print axioms outside
end Filter121.Convex
