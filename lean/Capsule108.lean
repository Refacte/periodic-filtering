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
namespace Filter108.Capsule108
set_option maxHeartbeats 2000000

theorem angular (x u v y : ℝ) (h : x^2+y^2=1) :
    u^2+v^2-(u*x+v*y)^2 = (u*y-v*x)^2 := by
  linear_combination -(u^2+v^2)*h

theorem support (x y u v r : ℝ) (hr : 0 ≤ r) (h : x^2+y^2=1)
    (hv : u^2+v^2 ≤ r^2) : u*x+v*y ≤ r := by
  nlinarith [angular x u v y h, sq_nonneg (u*y-v*x)]

theorem capsule (x y u v r w L : ℝ) (hr : 0 ≤ r) (h : x^2+y^2=1)
    (hv : u^2+v^2 ≤ r^2) (hw : 0 ≤ w) (hl : w ≤ L) :
    (w+u)*x+v*y ≤ L*max x 0 + r := by
  have hh : w*x ≤ L*max x 0 := by
    exact (mul_le_mul_of_nonneg_left (le_max_left x 0) hw).trans
      (mul_le_mul_of_nonneg_right hl (le_max_right x 0))
  linarith [support x y u v r hr h hv]

theorem loss (x D r d e : ℝ) (hd : 0 < D) (h : x ≤ D*r-d)
    (he : D*e ≤ d/2) : x/D - r + e ≤ -d/(2*D) := by
  field_simp
  linarith

theorem expRate (P : ℝ) (h : 3.14159 < P) :
    10.12 < (23*P/20)*(0.445+3*P/4) := by nlinarith

theorem reflect (u v c : ℝ) (h : u*v = 1) :
    1+u^2-2*u*c = u^2*(1+v^2-2*v*c) := by
  linear_combination (2*u*c-u*v-1)*h

theorem resolvent (u e : ℝ) (hu : u ≠ 0) (h : u-e ≠ 0) :
    e/(u*(u-e)) = 1/(u-e)-1/u := by field_simp; ring

theorem halfGrid (m N : ℕ) :
    (1:ℝ)/2 ≤ |(N:ℝ)+1/2-((m:ℝ)+1)| := by
  rcases Nat.lt_or_ge m N with h|h
  · have h' : (m:ℝ)+1 ≤ N := by exact_mod_cast h
    exact (show (1:ℝ)/2 ≤ (N:ℝ)+1/2-((m:ℝ)+1) by linarith).trans (le_abs_self _)
  · have h' : (N:ℝ) ≤ m := by exact_mod_cast h
    exact (show (1:ℝ)/2 ≤ -((N:ℝ)+1/2-((m:ℝ)+1)) by linarith).trans (neg_le_abs _)
#print axioms angular
#print axioms support
#print axioms capsule
#print axioms loss
#print axioms expRate
#print axioms reflect
#print axioms resolvent
#print axioms halfGrid

end Filter108.Capsule108
end
