import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Filter120.Scalar
-- A sufficient condition for strict monotonicity of the second residual.
theorem pivot (p a b h w : ℝ) (hp : 0 < p) (hp' : p ≤ 81/100)
    (ha : 95/100 ≤ a) (hb : 1 ≤ b) (hh : h ≤ 1/2)
    (hw : 0 ≤ w) (hw' : w ≤ 106/100) :
    2*p*h+a*b*(p^2+w^2-4) < 0 := by
  have hp2 : p^2 ≤ (81/100:ℝ)^2 := by nlinarith
  have hw2 : w^2 ≤ (106/100:ℝ)^2 := by nlinarith
  have hab : 95/100 ≤ a*b := by nlinarith
  have hz : p^2+w^2-4 ≤ -2 := by linarith
  have hmul := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) (show p^2+w^2-4 ≤ 0 by linarith)
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hh)]

theorem fixed_error (e p q r : ℝ) (hs : |e| ≤ p + q * |e|)
    (hq : q < 1) (hp : p ≤ (1-q)*r) : |e| ≤ r := by
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hq)]
#print axioms pivot
#print axioms fixed_error
end Filter120.Scalar
