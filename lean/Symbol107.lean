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
namespace Filter107.Symbol107
set_option maxHeartbeats 2000000

theorem coordinateDerivative (E x g c : ℝ) (he : 1+x ≤ E)
    (h0 : 0 ≤ E) (h1 : 0 ≤ g) (h2 : g ≤ 1)
    (hc : 2*(1-g) ≤ 1-c) : 0 ≤ E-c-x*g := by
  rcases le_total (-2) x with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) h1]

theorem diagonalGap (j h w P R : ℝ) (hh : j*h=P) (hr : R<P)
    (hw : |w| ≤ R) : 0 < j*h+w ∧ j*h+w < 2*P := by
  have := abs_le.mp hw
  constructor <;> linarith [this.1, this.2]

theorem transportScale (P v L : ℝ) (hp : 0 < P) (hl : 0 < L) :
    L/(L/P)=P ∧ v/(2*(L/P))=P/2*(v/L) := by
  constructor <;> field_simp

theorem cancellation (u l f : ℕ → ℝ) (n : ℕ)
    (h : ∑ p ∈ range (n+1), u p * l (n-p) = 0) :
    ∑ p ∈ range (n+1), u p * f p =
    ∑ p ∈ range (n+1), u p * (f p - l (n-p)) := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, h, sub_zero]

theorem firstGap (u v m x y : ℝ) (h : u*x+v*y=0) :
    u*(m+x)+v*y=u*m := by linarith

theorem phaseCorrection (a b c : ℝ) :
    -(b+1/2)*a + a*(1/2+a/12) + c = a^2/12-b*a+c := by ring

theorem poleNonzero (e d a r : ℝ) (hr : r < 1) (hr0 : 0 < r)
    (ha : 0 < a) (hd : d < 0) (hc : 2*d^2 ≤ e) :
    1 < (e-a*d)/(2*(1-r)*d^2) := by
  have h1 : 0 < 1-r := sub_pos.mpr hr
  have h2 : 0 < d^2 := by nlinarith
  apply (lt_div_iff₀ (by positivity)).2
  nlinarith [mul_neg_of_pos_of_neg ha hd, mul_nonneg hr0.le (sq_nonneg d)]

theorem residualAfterCancellation (a b c d : ℝ) (h : a+b=0) :
    a*(c-d)+b*(c+d) = -2*a*d := by
  linear_combination (c+d)*h

#print axioms coordinateDerivative
#print axioms diagonalGap
#print axioms transportScale
#print axioms cancellation
#print axioms firstGap
#print axioms phaseCorrection
#print axioms poleNonzero
#print axioms residualAfterCancellation

end Filter107.Symbol107
end
