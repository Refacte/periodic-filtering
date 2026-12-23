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
namespace Filter90.Price90
set_option maxHeartbeats 1200000

/- Two-periodic completion of the squares, resummation, and
the sign test for the subcritical threshold. -/
theorem innovation (A C H M N r g u v : ℝ) (h : H = (A+M)*g)
    (k : C = r*N+(A+M)*g^2) :
    A*u^2+2*H*u*v+C*v^2 = (A+M)*(u+g*v)^2-M*u^2+r*N*v^2 := by
  rw [h,k]
  ring

theorem invertConstraint (w x u v h k a b c g : ℝ) :
    (w+g*x)-(u+g*v)-(h+g*k)+c*(a+g*b) =
    (w-u-h+c*a)+g*(x-v-k+c*b) := by ring

theorem variance (y t : ℝ) :
    t*(1+y*t)*(1-y*t)-t^2*(1-y^2*t) = t*(1-t) := by ring

theorem covariance (y t : ℝ) :
    t*(1-y*t) + t^2*y = t := by ring

theorem residueSum (X Y y t : ℝ) (ht : 0 < 1-t) (hy : 0 < 1-t*y)
    (hk : 0 < 1-t*y^2) (hp : 0 < t) :
    (X^2 * (t*(1-t)/((1-t*y^2)*(1-t*y)^2)) -
     2*X*Y*(t/(1-t*y)^2)+Y^2*(t/(1-t)^2))/(t*(1-t)) =
    X^2/((1-t*y^2)*(1-t*y)^2) -
     2*X*Y/((1-t*y)^2*(1-t)) + Y^2/(1-t)^3 := by
  field_simp

theorem eliminate (H P A d : ℝ) :
    A * (H-2*d*P+d^2*A) = A*H-P^2+(P-d*A)^2 := by ring

theorem signPoly (s h : ℝ) :
    (5*s^2-1)*(1-s-h*s)+s*(s^3+4*s^2+3*s-4)*(h-1+s)
     = (1-s)*((1-s^2)*(s^2+4*s-1)-h*s*(s^2+3)) := by ring

theorem logDerivative (s : ℝ) (h : 0 < s) (h' : s < 1) :
    (s^2+3)*(s^2+4*s-1) < s*(8*s+12-4*s^2) := by
  have d : 0 < (1-s)*(s^3+9*s^2+3*s+3) := by
    have : 0 < 1-s := by linarith
    positivity
  linarith

theorem priceTest (r μ b : ℝ) (he : r*μ^2-b*μ+1=0) :
    (1-μ)-μ*(1-r*μ) = (b-2)*μ := by linarith

#print axioms innovation
#print axioms invertConstraint
#print axioms variance
#print axioms covariance
#print axioms residueSum
#print axioms eliminate
#print axioms signPoly
#print axioms logDerivative
#print axioms priceTest

end Filter90.Price90
end
