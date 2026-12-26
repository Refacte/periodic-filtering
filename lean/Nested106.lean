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
namespace Filter106.Nested106
set_option maxHeartbeats 2000000

theorem cdfStep (m n j : ℝ) :
    (m-n+j)*(2*m-2*j-1)-(m-n)*(2*m-1)=j*(2*n-2*j-1) := by ring

theorem massStep (m n j : ℝ) (h : m-n+j ≠ 0) (k : 2*m-2*j-1 ≠ 0) :
    1-(m-n)*(2*m-1)/((m-n+j)*(2*m-2*j-1)) =
    j*(2*n-2*j-1)/((m-n+j)*(2*m-2*j-1)) := by
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (mul_ne_zero h k)]
  ring

theorem stopIndex (k d e : ℝ) (hk : e*d ≤ (e-1)*(k+1)) :
    k+1 ≤ e*(k+1-d) := by linarith

theorem depth (d : ℝ) (hd : 0 < d) :
    0 < d^2/(1+d^2) ∧ d^2/(1+d^2) < 1 := by
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).2 (by linarith)

theorem optimizer (t d : ℝ) (hd : 0 < d) (ht : t = d^2/(1+d^2)) :
    (1-t)*d^2=t ∧ t/((1-t)*d^2)=1 := by
  have h : (1-t)*d^2=t := by rw [ht]; field_simp; ring
  have h' : 0 < t := by rw [ht]; positivity
  exact ⟨h, by rw [h]; exact div_self h'.ne'⟩

theorem coefficientDual (a b : ℕ → ℝ) (z : ℝ) (k : ℕ)
    (hz : 0 ≤ z) (h : ∀ j < k, |a j| ≤ z) (hb : ∑ j ∈ range k, |b j| ≤ 1) :
    |∑ j ∈ range k, a j * b j| ≤ z := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ j ∈ range k, z*|b j| := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h i (mem_range.mp hi)) (abs_nonneg _)
    _ = z * ∑ j ∈ range k, |b j| := by rw [mul_sum]
    _ ≤ z := by simpa using mul_le_mul_of_nonneg_left hb hz

#print axioms cdfStep
#print axioms massStep
#print axioms stopIndex
#print axioms depth
#print axioms optimizer
#print axioms coefficientDual

end Filter106.Nested106
end
