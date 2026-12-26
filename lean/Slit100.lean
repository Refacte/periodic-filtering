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
namespace Filter100.Slit100
set_option maxHeartbeats 1600000

theorem kernelGrowth (x s : ℝ) (hx : 1 ≤ x) (hs : 3 ≤ s) (hu : s ≤ 4) :
    3^2 * Real.exp (3*(x-3/2)) ≤ s^2 * Real.exp (s*(x-3/2)) := by
  have hp : 0 < s := by linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 3 / s)
  rw [Real.log_div (by norm_num) (by positivity)] at h
  have hc : 2 * Real.log 3 + 3*(x-3/2) ≤ 2 * Real.log s + s*(x-3/2) := by
    have hh : 2 * (1-3/s) ≥ (s-3)/2 := by
      field_simp
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hx)]
  have h1 := Real.exp_le_exp.mpr hc
  rw [Real.exp_add, Real.exp_add, two_mul, two_mul, Real.exp_add, Real.exp_add,
      Real.exp_log (by norm_num : (0:ℝ)<3), Real.exp_log hp] at h1
  linarith

theorem kernelFar (x s : ℝ) (hx : 3/2 ≤ x) (hs : 4 ≤ s) :
    4^2 * Real.exp (4*(x-3/2)) ≤ s^2 * Real.exp (s*(x-3/2)) := by
  apply mul_le_mul (by nlinarith) _ (Real.exp_pos _).le (sq_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (by linarith))

theorem verticalSign (s b a c r : ℝ) (hs : 3 ≤ s) (hb : 0 < b)
    (ha : a < 3*b) (hc : 0 ≤ c) (hr : -a ≤ r) :
    0 < b/s + c/s^2 + r/s^2 := by
  have hp : 0 < s := by linarith
  field_simp
  nlinarith

theorem bothParities (c a b n g q : ℝ) (hc : g*n < c)
    (ha : 0 ≤ a) (hb : |b| ≤ g*q) (hg : 0 < g) (hn : q < n) :
    g*(n-q) < c+a+b ∧ g*(n-q) < c+a-b := by
  have hv := abs_le.mp hb
  have : 0 < g*(n-q) := mul_pos hg (by linarith)
  constructor <;> linarith

theorem centerMargin (n q : ℝ) (hn : 75/100 < n) (hq : q < 568/1000) :
    18/100 < n-q := by linarith

theorem detMargin (n q : ℝ) (hn : 32/10 < n) (hq : q < 1919/1000) :
    128/100 < n-q := by linarith

theorem uniqueLift (k m : ℝ) (hk : k+5/100000*m<95/100)
    (hm : 0 ≤ m) (x : ℝ) (hx : 0 ≤ x) (h : x ≤ (k+4/100000*m)*x) :
    x=0 := by
  nlinarith [mul_nonneg hm hx,mul_le_mul_of_nonneg_right hk.le hx]

theorem residualRoom (r w k v : ℝ) (hw : 0 < w) (hk : k < 1)
    (hr : 104/100*r ≤ (1-k)*w) (hv : v ≤ 35/1000*(1-k)*w) :
    r+k*w+v < w := by nlinarith

#print axioms kernelGrowth
#print axioms kernelFar
#print axioms verticalSign
#print axioms bothParities
#print axioms centerMargin
#print axioms detMargin
#print axioms uniqueLift
#print axioms residualRoom

end Filter100.Slit100
end
