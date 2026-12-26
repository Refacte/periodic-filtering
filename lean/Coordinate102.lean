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
namespace Filter102.Coordinate102
set_option maxHeartbeats 2000000

theorem shiftRatio (h u v D : ℝ) (hu : u ≠ 0) (hw : v/u = 1+(1/u+h)*D) :
    1+h*v = (1+h*u)*(1+h*D) := by
  field_simp at hw
  nlinarith [congrArg (fun x : ℝ => h*x) hw]

theorem exponentRatio (h r w : ℝ) (hp : 1+h*r ≠ 0) :
    h+h*(r/(1+h*r))*(w-h) = h*(1+r*w)/(1+h*r) := by
  field_simp
  ring

theorem inverseChart (r h : ℝ) (hp : 1+h*r ≠ 0) :
    (1-h*(r/(1+h*r)))*(1+h*r)=1 := by
  field_simp
  ring

theorem derivativeColumn (d r q D x : ℝ) (hd : d ≠ 0) (hr : d-r*q ≠ 0)
    (hx : x = D^2/2-r*D+r*(D+q*x)/d) :
    D+q*x = D+q*(D^2/2-r*D+r*D/d)/(1-r*q/d) := by
  have hz : 1-r*q/d ≠ 0 := by
    rw [show 1-r*q/d=(d-r*q)/d by field_simp]
    exact div_ne_zero hr hd
  have he : x*(1-r*q/d)=D^2/2-r*D+r*D/d := by
    linear_combination hx
  rw [← he, ← mul_assoc, mul_div_cancel_right₀ _ hz]

theorem freeRow (a b c d u v : ℝ) (ha : a ≠ 0)
    (hs : a*d-b*c=0) (hf : a*u+b*v=0) :
    c*u+d*v=0 := by
  apply mul_left_cancel₀ ha
  linear_combination c*hf+v*hs

theorem determinant (r m k x : ℝ) (hm : m ≠ 0) :
    k*(1+x/m)*(1+r*m*x)=k+(k/m+k*r*m)*x+k*r*x^2 := by
  field_simp
  ring

theorem linearAbsorb (h x : ℝ) (hl : 0 ≤ h) (hh : h ≤ 1/10^20) :
    10^9*h*x ≤ h/20+x^2/10 := by
  nlinarith [sq_nonneg (x-5*10^9*h), mul_le_mul_of_nonneg_right hh hl]

theorem jetBall (h : ℝ) (hl : 0 < h) (hh : h ≤ 1/10^20) :
    863*119*1000*(15*h)^2*2000^2 < 10^17*h^2 ∧
    465/100*h+10^17*h^2 < 10*h ∧
    863*119*5000*(15*h)*2000^2 < 1/100 := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_pos_of_pos hl]
  · nlinarith [mul_le_mul_of_nonneg_right hh hl.le]
  · linarith

#print axioms shiftRatio
#print axioms exponentRatio
#print axioms inverseChart
#print axioms derivativeColumn
#print axioms freeRow
#print axioms determinant
#print axioms linearAbsorb
#print axioms jetBall

end Filter102.Coordinate102
end
