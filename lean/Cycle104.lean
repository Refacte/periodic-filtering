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
namespace Filter104.Cycle104
set_option maxHeartbeats 2000000

theorem firstRows (a b t u c : ℝ)
    (h : (2+c)*a-(1+a)*t+(2-c)*b+(1+b)*u = 0)
    (g : (2+c)*b-(1+b)*u+(2-c)*a+(1+a)*t = 0) :
    a+b = 0 ∧ (1+a)*(t-c)=(1+b)*(u-c) := by
  constructor <;> linarith

theorem cycleChart (h d : ℝ) (x : ℝ) (hx : x^2 = -h) :
    -1+x^2*d = -(1+h*d) := by rw [hx]; ring

theorem squareLoss (x y e : ℝ) (hp : 0 < x+y)
    (h : |x^2-y^2| ≤ e) : |x-y| ≤ e/(x+y) := by
  apply (le_div_iff₀ hp).2
  rw [← abs_of_pos hp, ← abs_mul, show (x-y)*(x+y)=x^2-y^2 by ring]
  exact h

theorem blockDet (w p b g a r d : ℝ) (hd : w*d = a*g-b) :
    (2-p)*(-r*(a*(g+(p+2)*b)-b))-w*(-r*(a*w*b+(p+2)*d)) =
    r*((2+p)*(a*(g+(p-2)*b)-b)+w*(a*w*b+(p-2)*d)) := by
  linear_combination 4*r*hd

theorem twoTrace (a b c d p q s t : ℝ) :
    (a*p+b*s)+(c*q+d*t)=(p*a+q*c)+(s*b+t*d) := by ring

theorem charEq (z r d f m : ℝ) (h : z = f/(r^2*d))
    (hr : r ≠ 0) (hd : d ≠ 0)
    (hM : m^2-z*m+1/r^2=0) :
    d*(1+(r*m)^2)-f*m=0 := by
  rw [h] at hM
  field_simp at hM
  linarith

theorem multiplierDerivative (d r m f : ℝ) :
    2*d*(r*m)^2-f*m = (2*d*r^2*m-f)*m := by ring

theorem ratioError (h a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    h/a-h/b=h*(b-a)/(a*b) := by field_simp

#print axioms firstRows
#print axioms cycleChart
#print axioms squareLoss
#print axioms blockDet
#print axioms twoTrace
#print axioms charEq
#print axioms multiplierDerivative
#print axioms ratioError

end Filter104.Cycle104
end
