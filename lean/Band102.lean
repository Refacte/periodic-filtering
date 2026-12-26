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
namespace Filter102.Band102
set_option maxHeartbeats 2000000

theorem decayWeight (t h : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/25)
    (hh : 0 ≤ h) (hv : h ≤ 1/100) :
    (1+21/2*t+3/5*h)/((1+h)*(1+179/10*t)) ≤ 1-4*t-h/5 := by
  rw [div_le_iff₀ (by positivity)]
  have h₁ : 1-4*t-h/5 ≥ 4/5 := by linarith
  have h₃ : 0 ≤ (1-4*t-h/5)*h*(179/10*t) := by
    have hx : 0 ≤ 1-4*t-h/5 := by linarith
    positivity
  nlinarith [mul_le_mul_of_nonneg_right hu ht, mul_le_mul_of_nonneg_right hu hh,
    mul_le_mul_of_nonneg_right hv hh]

theorem ball (t h x y r : ℝ) (hh : 0 < h) (ht : 0 ≤ t)
    (hx : x ≤ 1-4*t-h/5) (hy : y ≤ t) (hr : r ≤ t) :
    x+y+r < 1 ∧ x+y ≤ 1-h/5 := by constructor <;> linarith

theorem conjugacy (h r l c : ℝ) (hh : h ≠ 0) (hl : l ≠ 0)
    (hc : 2*h*l^2*c=1+h*r) : c=(1+h*r)/(2*h*l^2) := by
  field_simp
  linarith

theorem shiftSlope (r g g₀ b x : ℝ) (h : b=g₀+g-r)
    (h₁ : 2*x + 1/2 + g₀ + g = r) :
    2*x = -b-1/2 := by linarith

theorem logExpansion (r p b w l k : ℝ) :
    (r*l+b+w)^2/8-(p+r/2)*l/2+k =
    (r^2/8)*l^2+(r*(b+w)/4-r/4-p/2)*l+((b+w)^2/8+k) := by ring

theorem centerMargin (s : ℝ) (hs : 3 ≤ s) :
    375/1000/9+(s*130/1000+212/1000-88/100)/s^2 > 9/1000 := by
  have h : 0 < s := by linarith
  field_simp
  nlinarith

theorem determinantMargin (s : ℝ) (hs : 3 ≤ s) :
    1617/1000/9+(s*562/1000+905/1000-316/100)/s^2 > 1/10 := by
  have h : 0 < s := by linarith
  field_simp
  nlinarith

theorem bridgeMargin (x y : ℝ) (hx : 1/10^6 < x) (hy : |x-y| ≤ 6/10^7) :
    0 < y := by linarith [le_abs_self (x-y)]

#print axioms decayWeight
#print axioms ball
#print axioms conjugacy
#print axioms shiftSlope
#print axioms logExpansion
#print axioms centerMargin
#print axioms determinantMargin
#print axioms bridgeMargin

end Filter102.Band102
end
