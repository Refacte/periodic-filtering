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
namespace Filter85.Sharp85
set_option maxHeartbeats 1200000

theorem hatMass (x y : ℝ) :
    x-x^2/2+y-y^2/2 = 1-((1-x)^2+(1-y)^2)/2 := by ring

theorem twoFaces {x y : ℝ} (h : (1-x)^2+(1-y)^2 < 1) :
    1/2 < x-x^2/2+y-y^2/2 := by rw [hatMass]; linarith

theorem origin {r l : ℝ} (hl : 1-r^2 < l*(1+r^2)) :
    r*(1-r-l*r) < l-1+r := by linarith

theorem interior {r l : ℝ} (hr : 0 < r) (hl : 1-r^2 < l*(1+r^2)) :
    (1-r-l*r)*(1+r^2) < (1-r)^2 := by
  linarith [mul_lt_mul_of_pos_left hl hr]

theorem signPolynomial {x : ℝ} (h : 2 ≤ x) :
    0 ≤ 90-30*(2*x+1)+(2*x+1)*(2*x)*(2*x-1) := by
  have hp : 0 ≤ 2*x^2+4*x-0 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hp]

theorem squareCompletion (h p w u : ℝ) (hp : 0 ≤ p)
    (hu : 0 ≤ u) (hh : 0 ≤ h) (hc : 1-p=h^2/8)
    (he : 1/8 ≤ 155/1000*p) :
    h*(27/100+p*(15/100*(1-h*w+8/100*h^2)-w^2/2)) ≤
    h*27/100-u+p*(1-h*w+8/100*h^2+h*u/2)*(u+15/100*h) := by
  have h1 := mul_nonneg (sub_nonneg.mpr he) (mul_nonneg (sq_nonneg h) hu)
  have h2 := mul_nonneg (mul_nonneg hp hh) (sq_nonneg (u-w))
  linarith [congrArg (fun x : ℝ => x*u) hc]

theorem lowRange {p w t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 73/100) (ht : 0 ≤ t) :
    0 < 27/100+p*(15/100*t-w^2/2) := by
  have h1 := mul_le_mul hw' hw' hw (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h1 hp, mul_nonneg hp ht]

theorem highRange {p w t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 719/800)
    (hw : 0 ≤ w) (hw' : w ≤ 81/100) (ht : 2058/10000 ≤ t) :
    0 < 27/100+p*(15/100*t-w^2/2) := by
  have h1 := mul_le_mul hw' hw' hw (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left ht hp]

theorem strictKappa {s h : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hd : 0 < h-1+s) (hw : s*(h-1+s) < 1-s-h*s) :
    s^2*(3*s+5)*(h-1+s) < (5*s+3)*(1-s-h*s) := by
  have a : s*(3*s+5) < 5*s+3 := by nlinarith
  linarith [mul_lt_mul_of_pos_right a (mul_pos hs hd),
    mul_lt_mul_of_pos_left hw (show 0 < 5*s+3 by linarith)]

theorem ratioContract {a b c : ℝ} (ha : 0 < a) (h : a+c < b) (hc : c ≤ a) :
    a*c < (b-c)^2 := by nlinarith

theorem alternating {a b c x y z q e : ℝ} (h : (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x))
    (ha : q+e ≤ a) (hb : b ≤ q-e) (hc : q+e ≤ c)
    (hx : |x-a| < e) (hy : |y-b| < e) (hz : |z-c| < e) : False := by
  rw [abs_lt] at hx hy hz
  rcases h with h|h <;> linarith

#print axioms hatMass
#print axioms twoFaces
#print axioms origin
#print axioms interior
#print axioms signPolynomial
#print axioms squareCompletion
#print axioms lowRange
#print axioms highRange
#print axioms strictKappa
#print axioms ratioContract
#print axioms alternating

end Filter85.Sharp85
end
