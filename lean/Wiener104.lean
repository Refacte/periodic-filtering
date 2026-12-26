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
namespace Filter104.Wiener104
set_option maxHeartbeats 2000000

theorem truncateCost (p q e f d : ℝ) :
    (p+e)*(q+f)-p*q+d=d+e*(q+f)+p*f := by ring

theorem inverseError (p e r : ℝ) (hr : r < 1)
    (h : e ≤ (p+e)*r) : e ≤ p*r/(1-r) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-r)).2
  linarith

theorem divideBackwards (c b d t : ℝ) (h : b*t=d+c) :
    t*b-d=c := by linarith

theorem divisionCost (r e c : ℝ) (hr : 1 < r) (h : r*e ≤ e+c) :
    e ≤ c/(r-1) := by
  apply (le_div_iff₀ (by linarith : 0 < r-1)).2
  linarith

theorem neumannBudget (r f q : ℝ) (h : 0 < r) (h₁ : f ≤ r/2)
    (h₂ : q ≤ 1/100) : f+q*r < r := by
  nlinarith

theorem cycleInverse (a b c d p q : ℝ) :
    a*(d*p-b*q)+b*(a*q-c*p)=(a*d-b*c)*p ∧
    c*(d*p-b*q)+d*(a*q-c*p)=(a*d-b*c)*q := by constructor <;> ring

theorem scaledPrefix (r : ℝ) (hr : 1 ≤ r) (k : ℕ) :
    (k:ℝ)*(r-1) ≤ r^k := by
  have h : 1+(k:ℝ)*(r-1) ≤ r^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ r),
        show 0 ≤ (k:ℝ)*(r-1)^2 by positivity]
  linarith

theorem sumError (a : ℕ → ℝ) (r : ℝ) (hr : 1 < r)
    (n : ℕ) (e : ℝ) (h : ∑ i ∈ range n, |a i| * r^i ≤ e) :
    |∑ i ∈ range n, (i:ℝ)*a i| ≤ e/(r-1) := by
  apply (le_div_iff₀ (by linarith : 0 < r-1)).2
  apply le_trans (mul_le_mul_of_nonneg_right
    (Finset.abs_sum_le_sum_abs _ _) (by linarith : 0 ≤ r-1))
  rw [sum_mul]
  apply le_trans _ h
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg i)]
  convert mul_le_mul_of_nonneg_left (scaledPrefix r hr.le i) (abs_nonneg (a i)) using 1
  ring

#print axioms truncateCost
#print axioms inverseError
#print axioms divideBackwards
#print axioms divisionCost
#print axioms neumannBudget
#print axioms cycleInverse
#print axioms scaledPrefix
#print axioms sumError

end Filter104.Wiener104
end
