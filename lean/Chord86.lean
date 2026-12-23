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
namespace Filter86.Chord86
set_option maxHeartbeats 1200000

theorem derivativeMargin {x g : ℝ} (hx : x^2 ≤ 121/100) (hg : 1 ≤ g)
    (hg' : g ≤ 1+x^2/3) : x^2/2 ≤ x^2-g*(g-1) := by
  have h := mul_nonneg (sub_nonneg.mpr hg') (show 0 ≤ g+x^2/3 by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x)]

theorem chordEliminate {p q x y W S : ℝ}
    (h : p*(x-W)=q*(y-W)) (k : p*x+q*y=(S+W)*(p+q)) :
    2*p*q*(y-x) = S*(p^2-q^2) := by
  linear_combination -(p+q)*h + (p-q)*k

theorem extrapolate {m n v h b : ℝ} (hm : m ≤ 1) (hn : 0 < n) (hh : 0 < h)
    (hv : 0 < v) (hb : n ≤ b) (he : v*b ≤ h*m*n/3) :
    v ≤ h/3 := by
  apply le_of_mul_le_mul_right _ hn
  linarith [mul_le_mul_of_nonneg_left hb hv.le, mul_le_mul_of_nonneg_right hm (mul_pos hh hn).le]

theorem seriesTail {h y : ℝ} (hh : h^2 ≤ 121/100)
    (hy : (y-1)*(1-(2*h)^2/20) ≤ (2*h)^2/6) : y < 17/8 := by
  by_contra! h'
  nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 1-(2*h)^2/20 by linarith)]

theorem noChordCycle {a b v h z : ℝ} (hh : 0 < h) (ha : h/4 ≤ a)
    (hb : h^2/8 ≤ b) (hv : 0 < v) (hu : v ≤ h/3)
    (hs : z < 17/8) (hl : h*(v+a)+b ≤ z*(h*v)) : False := by
  nlinarith [mul_lt_mul_of_pos_right hs (mul_pos hh hv),
    mul_le_mul_of_nonneg_left ha hh.le, mul_le_mul_of_nonneg_left hu hh.le]

theorem alternatingOrder {a x y z : ℝ} (h : x < 0) (hy : 0 < y) (hz : z ≤ 0)
    (k : y*a+2*y-x-z ≤ y*a) : False := by linarith

theorem shootBound {d t p c : ℝ} (h : 0 ≤ d)  (hb : 2*d ≤ p*t) (hw : d*t^2 ≤ c) :
    4*d^3 ≤ c*p^2 := by
  have g : (2*d)^2 ≤ (p*t)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left g h, mul_le_mul_of_nonneg_right hw (sq_nonneg p)]
#print axioms derivativeMargin
#print axioms chordEliminate
#print axioms extrapolate
#print axioms seriesTail
#print axioms noChordCycle
#print axioms alternatingOrder
#print axioms shootBound

end Filter86.Chord86
end
