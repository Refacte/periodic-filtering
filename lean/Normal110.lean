import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace Filter110.Normal110
set_option maxHeartbeats 2000000

theorem doubleFactor (x h k : ℂ) :
    x^2*(h+x^2)^2*k = ((-x*(h+x^2))^2)*k := by ring

theorem fastScale (d p q c : ℂ) (hd : d ≠ 0) (hq : q ≠ 0)
    (he : 1/d * p / q = c / q) : p*d = c*d^2 := by
  field_simp at he
  rw [show p = c*d by linear_combination he]
  ring

theorem generatorCancellation (x h σ : ℂ)
    (hx : x ≠ 0) :
    (-2/x^3)*(-x*(h+x^2)/(2*(1-σ*x^2))) =
        (1+h*(1/x^2))/(1-σ*x^2) := by
  field_simp
  ring

theorem parityEven (x y v : ℂ) :
    (v*x + (-v)*y)/2 = v*((x-y)/2) := by ring

theorem parityShift (x y : ℂ) : (x+y)/2 - (x-y)/2 = y := by ring

theorem contourSign (left right seg caps localValue shifted : ℂ)
    (he : left - right + caps + seg = shifted) :
    localValue - shifted + seg + (left-right) = localValue - caps := by
  linear_combination he

theorem fourPoint (x y z w i : ℂ) (hi : i^2 = -1) :
    ((x+y+z+w)+i*(-i*x-y+i*z+w)-(-x+y-z+w)-i*(i*x-y-i*z+w))/4=x := by
  linear_combination ((z-x)/2)*hi

#print axioms doubleFactor
#print axioms fastScale
#print axioms generatorCancellation
#print axioms parityEven
#print axioms parityShift
#print axioms contourSign
#print axioms fourPoint

end Filter110.Normal110
end
