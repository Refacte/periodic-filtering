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
namespace Filter109.Force109
set_option maxHeartbeats 2000000

theorem gain (a e v : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e)
    (h : v ≤ a/3+5*e) : (1.12:ℝ)*v ≤ (0.38:ℝ)*a+6*e := by
  linarith

theorem transportBudget (a e : ℕ → ℝ) (n : ℕ) (ht : a n = 0) (h0 : 0 ≤ a 0)
    (h : ∀ j < n, a j ≤ 1.12/3*a (j+1) + 5*e j)
    (hE : ∑ j ∈ range n, e j ≤ 1/10^18) :
    ∑ j ∈ range n, a j ≤ 1/10^17 := by
  have hs := sum_le_sum (s := range n) (fun i hi => h i (mem_range.mp hi))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  have hi : (∑ j ∈ range n, a (j+1)) + a 0 = (∑ j ∈ range n, a j) + a n := by
    rw [← sum_range_succ',sum_range_succ]
  linarith

theorem translationBudget (a d : ℕ → ℝ) (n : ℕ)
    (h : ∀ j < n, |d j - d (j+1)| ≤ 100*a j)
    (ha : ∑ j ∈ range n, a j ≤ 1/10^17) :
    |d 0-d n| ≤ 1/10^15 := by
  have hs := sum_le_sum (s := range n) (fun i hi => h i (mem_range.mp hi))
  rw [← mul_sum] at hs
  have hk := abs_sum_le_sum_abs (fun j => d j-d (j+1)) (range n)
  rw [sum_range_sub'] at hk
  linarith

theorem forceDifference (a b c r : ℝ)
    (h : |a-b| ≤ r) (k : |b-c| ≤ r) : |a-c| ≤ 2*r := by
  rw [abs_le] at *
  constructor <;> linarith

theorem prefixPower (i : ℝ) (hi : 101 ≤ i) : 61 < (1-3*0.116)*i := by
  linarith

theorem slabDistance (r u : ℝ) (hr : (0.99:ℝ) ≤ r) (hu : u ≤ 0.1) :
    (1.2:ℝ)^2 < r^2 + 1 - 2*r*u := by
  nlinarith [mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ 0.1-u by linarith)]

#print axioms gain
#print axioms transportBudget
#print axioms translationBudget
#print axioms forceDifference
#print axioms prefixPower
#print axioms slabDistance

end Filter109.Force109
end
