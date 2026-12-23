import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter88.Barrier88
set_option maxHeartbeats 1200000

theorem leftBuffer (x y a : ℝ) :
    (x+a*y)^2+(a*x)^2 = (1+a^2)*x^2+2*a*x*y+a^2*y^2 := by ring

theorem priceOne {r : ℝ} (hr : r < 1) (s x : ℝ) :
    let u := (1-r)/2
    (s+x)^2*u^2/(1-r) = (s+x)^2*(1-r)/4 := by
  intro u
  have ht : 0 < 1-r := by linarith
  unfold u
  field_simp
  ring

theorem priceTwo {z : ℝ} (hz : z < 1) (m : ℝ) :
    z*((1-z)*(1-m^2))^2/(1-z) = z*(1-z)*(1-m^2)^2 := by
  have ht : 0 < 1-z := by linarith
  field_simp

theorem eigenBound {L D c : ℝ} (h : 0 < L-c)
    (hd : 0 ≤ (L-c)*(1-L-c)-D^2) (x y : ℝ) :
    c*(x^2+y^2) ≤ L*x^2+2*D*x*y+(1-L)*y^2 := by
  apply le_of_mul_le_mul_left _ h
  linarith only [sq_nonneg ((L-c)*x+D*y), mul_nonneg hd (sq_nonneg y)]

theorem perturbed {ε a b c : ℝ} (ha : |a| ≤ ε) (hb : |b| ≤ ε) (hc : |c| ≤ ε)
    (x y : ℝ) : |a*x^2 + 2*b*x*y + c*y^2| ≤ 2*ε*(x^2+y^2) := by
  have he := le_trans (abs_nonneg a) ha
  refine le_trans (abs_add_le _ _) ?_
  refine le_trans (add_le_add_left (abs_add_le _ _) _) ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x),
    abs_of_nonneg (sq_nonneg y), abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := mul_le_mul_of_nonneg_left (show 2 * |x| * |y| ≤ x^2+y^2 by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]) he
  linarith only [h, mul_le_mul_of_nonneg_right ha (sq_nonneg x),
    mul_le_mul_of_nonneg_right hc (sq_nonneg y),
    mul_le_mul_of_nonneg_right hb (mul_nonneg (abs_nonneg x) (abs_nonneg y))]

theorem farCell : (994/1000 : ℝ)*(16/100)*(49/100)^8*(1/10^6)^2 > (1/10^9)^2 := by norm_num

theorem witnessShort :
    (66/1000 : ℝ)*(997/3000)^2 < 10*(1/5)*(49/10)*(65/1000)^2*(18/100) := by
  norm_num

theorem witnessLong : (66/1000 : ℝ)*(997/3000)^4 <
    10*(1/5)*(49/10)*(65/1000)^2*(99/1000)*(4/5)^4 := by norm_num

theorem envelope {p q x : ℝ} (h : p+2*q=1) :
    1-p*x-2*q*x^2 = (1-x)*(1+2*q*x) := by
  linear_combination -x*h

#print axioms leftBuffer
#print axioms priceOne
#print axioms priceTwo
#print axioms eigenBound
#print axioms perturbed
#print axioms farCell
#print axioms witnessShort
#print axioms witnessLong
#print axioms envelope

end Filter88.Barrier88
end
