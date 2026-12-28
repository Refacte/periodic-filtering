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
namespace Filter109.Phase109
set_option maxHeartbeats 2000000

theorem coordinateDerivative (h U V s E : ℂ) (hu : V = h*U + E) :
    h*((1+h*s)*U-s*V) + (1+h*s)*E = V := by
  rw [hu]
  ring

theorem jumpPhase (s c w : ℂ) (hs : s ^ 2 = 1) :
    (-s)*c*(s*w) = -(c*w) := by
  linear_combination -c*w*hs

theorem oddProjection (e o : ℂ) : ((e+o)-(e-o))/2 = o := by ring

theorem evenCancel (k : ℕ) (a : ℂ) :
    a - (-1:ℂ)^(2*k)*a = 0 := by
  rw [pow_mul]
  norm_num

theorem oddSurvive (k : ℕ) (a : ℂ) :
    (a - (-1:ℂ)^(2*k+1)*a)/2 = a := by
  rw [pow_succ,pow_mul]
  norm_num

theorem circleOrientation (o i j n : ℂ) (h : o-i+j=0) :
    n-o=(n-i)+j := by linear_combination -h

theorem topOrientation (p : ℂ) (h : p ≠ 0) : (-2)*(-p)/(2*p)=1 := by
  field_simp

theorem kernelCancel (a b : ℂ) (h : b ≠ 0) :
    (a+b)/b - 1 = a/b := by
  field_simp
  ring

theorem stationarity (x u d h v : ℂ) (hu : u ≠ 0) (he : u*(x+d)=v) :
    -h*x/2 = h*d/2-h*(v/u)/2 := by
  rw [← he, mul_div_cancel_left₀ _ hu]
  ring

theorem negativeLog (a b : ℝ) (ha : a < -0.03927) (hb : 0 < b) : a/b < 0 :=
  div_neg_of_neg_of_pos (by linarith) hb

#print axioms coordinateDerivative
#print axioms jumpPhase
#print axioms oddProjection
#print axioms evenCancel
#print axioms oddSurvive
#print axioms circleOrientation
#print axioms topOrientation
#print axioms kernelCancel
#print axioms stationarity
#print axioms negativeLog

end Filter109.Phase109
end
