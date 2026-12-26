import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace Filter102.Startup102
set_option maxHeartbeats 2000000

theorem meshProduct (m n h e : ℝ) (hm : 0 ≤ m) (hn : 2*m ≤ n)
    (hh : 0 ≤ h) (he : e ≤ h) (hs : n*h/2 ≤ 0.001) :
    8*m*e ≤ 0.008 := by
  linarith [mul_le_mul_of_nonneg_left he hm, mul_le_mul_of_nonneg_right hn hh]

theorem higherWidth (s prev mid v : ℝ) (hs : 0 ≤ s) (hp : 6*s ≤ prev)
    (hm : 0 ≤ mid) (hv : 0 ≤ v) (c : ℝ) :
    0 ≤ (c^2-3)*s + 2*mid + prev + v := by
  linarith [mul_nonneg (sq_nonneg c) hs]

theorem mixedCost (S V u c : ℝ) (hs : 0 ≤ S) (hc : c ≤ 1)
    (hh : S + u*V ≤ 5.6) :
    0.008 * (2 * 1.12) * (c*S + u*V) < 0.104 := by
  linarith [mul_le_mul_of_nonneg_right hc hs]

theorem oddDeterminant (a p j : ℝ) (hp : 0 < p) (ha : 1.34*p ≤ a)
    (hj : 2.552*a - 2.475*p - 0.104*p ≤ j) :
    0.83*p < j := by
  linarith

theorem evenDeterminant (a b k p j : ℝ) (hp : 0 < p)
    (ha : 1.34^2*p ≤ a) (hb : b ≤ 1.35*p) (hk : k ≤ 0.12*p)
    (hj : 1.900*a - 2.081*b - 2.475*k + 1.15*p - 0.104*p ≤ j) :
    1.35*p < j := by
  linarith

theorem fifthIdentity (q e a t A G d : ℝ) (h₁ : q*a = t+A) (h₂ : e*t = a+G) :
    G + e*A - (q*e-1)*d/2.75 = (q*e-1)*(a-d/2.75) := by
  linear_combination -e*h₁ - h₂

theorem lagCompensation (a b s : ℝ) (hb : 0 ≤ b)
    (hs : s ≤ 5*b) (he : a ≤ 1 - 2.75/5) (hn : 0 ≤ s) :
    a*s ≤ 2.75*b := by
  linarith [mul_le_mul_of_nonneg_right he hn]

theorem fifthKernel (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) :
    0.24 ≤ 1+x*y-0.76*(x+y) := by
  linarith [mul_nonneg hx hy, mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]

#print axioms meshProduct
#print axioms higherWidth
#print axioms mixedCost
#print axioms oddDeterminant
#print axioms evenDeterminant
#print axioms fifthIdentity
#print axioms lagCompensation
#print axioms fifthKernel
end Filter102.Startup102
