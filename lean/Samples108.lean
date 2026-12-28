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
namespace Filter108.Samples108
set_option maxHeartbeats 2000000

theorem coefficientRatio (j i : ℝ) (h : 0 ≤ i) :
    (j^2-i^2)/((i+1)*(i+1/2)) = 4*(j^2-i^2)/((2*i+2)*(2*i+1)) := by
  have h₁ : 0 < i+1/2 := by linarith
  field_simp
  ring

theorem upperFactor (i j m : ℝ) (hj : 0 ≤ j) (hm : j ≤ m) :
    j^2-i^2 ≤ m^2 := by nlinarith [sq_nonneg i]

theorem lowerFactor (i n m : ℝ) (hi : 0 ≤ i) (hn : i ≤ n) (hm : 2*n ≤ m) :
    3*m^2/4 ≤ m^2-i^2 := by
  nlinarith [mul_nonneg (show 0 ≤ m-2*i by linarith) (show 0 ≤ m+2*i by linarith)]

theorem recurrenceSign (i n a b : ℕ) (h : a = n-i) (u : b = i) (hi : i ≤ n) :
    (-1:ℝ)^a*(-1:ℝ)^b=(-1:ℝ)^n := by
  rw [← pow_add,h,u,Nat.sub_add_cancel hi]

theorem growthUnit (n m c : ℝ) (hn : n ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0) :
    (m/n)^2 / (c/m) = m^3/(c*n^2) := by
  field_simp

theorem witnessSize (n m : ℝ) (hn : 0 < n) :
    m*4*(3*m^2/4)/(2*n)^2 = 3*m^3/(4*n^2) := by
  field_simp
  ring

theorem minimax (a z E : ℝ) (h₁ : |z-a| ≤ E) (h₂ : |z+a| ≤ E) : |a| ≤ E := by
  rw [abs_le] at *
  constructor <;> linarith

theorem chebStep (x a b u : ℝ) (hx : |x| ≤ 5) (ha : |a| ≤ u) (hb : |b| ≤ u) :
    |2*x*a-b| ≤ 11*u := by
  have h : |x| * |a| ≤ 5*u := mul_le_mul hx ha (abs_nonneg _) (by norm_num)
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

#print axioms coefficientRatio
#print axioms upperFactor
#print axioms lowerFactor
#print axioms recurrenceSign
#print axioms growthUnit
#print axioms witnessSize
#print axioms minimax
#print axioms chebStep


end Filter108.Samples108
end
