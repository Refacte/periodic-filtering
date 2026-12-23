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
namespace Filter86.Trace86
set_option maxHeartbeats 1200000

theorem patch {s h u : ℝ} (a : (8-4*u)*s = u^2)
    (b : h = s+u/2) : h^2 = s^2+2*s ∧ -1/2-2*s+2*h = -1/2+u := by
  rw [b]; constructor <;> nlinarith

theorem deficitBack {v z : ℝ} (hv : 0 ≤ v) (h : v^2 = 1-z) (hz : 0 ≤ z) :
    (1-v)^2 ≤ z^2 ∧ 2*(1-v)-(1-v)^2 = z := by
  have h1 : v ≤ 1 := by nlinarith
  have h2 : 1-v ≤ z := by nlinarith
  constructor <;> nlinarith

theorem weightedGain {r q u e : ℝ} (hr : 1/3 ≤ r) (hq : 1/64 ≤ q)
    (he : 0 ≤ e) (hu : 39*e ≤ u) : e/16 ≤ r^2*q*u := by
  have h : 1/9 ≤ r^2 := by nlinarith
  have h' : 1/576 ≤ r^2*q := by
    linarith [mul_le_mul h hq (by norm_num) (sq_nonneg r)]
  linarith [mul_le_mul h' hu (by linarith) (by linarith)]

theorem velocity {e d u : ℝ} (he : e ≤ 1/128) (hd : 0 ≤ d) (hu : u ≤ 25*e) :
    39*e ≤ (1-2*d)*(-1/2+64*e)-(-1/2+u) := by
  nlinarith [mul_le_mul_of_nonneg_right he hd]

theorem netGain {e : ℝ} (he : 0 < e) (h : e ≤ 1/1000000) :
    e/32 < e/16-4000*e^2-160*e^4 := by
  have h1 : e^2 ≤ e/1000000 := by nlinarith
  have h2 : e^4 ≤ e^2 := by nlinarith [mul_nonneg (sq_nonneg e) (show 0 ≤ 1-e^2 by nlinarith)]
  linarith

theorem forcedTap {b p x e : ℝ} (hp : 0 < p) (he : 0 < e) (hx : 0 < x)
    (hs : x ≤ 360000*e^4) (h : p*e/32 ≤ -b*x) :
    b ≤ -p/(2^24*e^3) := by
  have h1 : b < 0 := by
    by_contra! h'
    nlinarith [mul_pos hp he, mul_nonneg h' hx.le]
  apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^24*e^3)).mpr
  apply le_of_mul_le_mul_right _ he
  nlinarith [mul_pos hp he, mul_le_mul_of_nonpos_left hs h1.le]

theorem geometricLoss {x s : ℝ} (hs : 0 ≤ s) (h : s^2 = x) (h' : s ≤ 1) :
    x ≤ 2*s-x ∧ 2*s-x ≤ 1 := by constructor <;> nlinarith
#print axioms patch
#print axioms deficitBack
#print axioms weightedGain
#print axioms velocity
#print axioms netGain
#print axioms forcedTap
#print axioms geometricLoss

end Filter86.Trace86
end
