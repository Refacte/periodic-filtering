import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Filter99.Triple99
set_option maxHeartbeats 1600000

theorem splitRow (q e w c h t : ℝ)
    (hh : (q*e-1)*h=e*w+c) (ht : (q*e-1)*t=w+q*c) (hn : q*e-1 ≠ 0) :
    q*h=t+w ∧ e*t=h+c := by
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination q * hh - ht
  · apply mul_left_cancel₀ hn
    linear_combination e * ht - hh

theorem charge (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ (44/10)*u) :
    (1-(39/10)/(44/10))*v ≤ (39/10)*u := by linarith

theorem paired (r h : ℝ) : r*h+(2-r)*h=2*h := by ring

theorem absorb (a t l u b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : l*a ≤ t) (hu : t ≤ u*a) :
    b*(l*a-t)+c*(t-u*a) ≤ 0 := by
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hl))
    (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hu))

theorem jacobianQuadratic (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) :
    1/3 ≤ 1+x*y-(16/25)*(x+y) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]

theorem jacobianLinear (a : ℝ) (ha : a ≤ 29/100) :
    4/5 ≤ 2-3*(14/100)-2*a-2*a/3 := by linarith
#print axioms splitRow
#print axioms charge
#print axioms paired
#print axioms absorb
#print axioms jacobianQuadratic
#print axioms jacobianLinear

end Filter99.Triple99
end
