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
namespace Filter105.Remainder105
set_option maxHeartbeats 2000000

theorem transferChain (n c x y : ℝ) (h : n+1 ≠ 0) :
    4*n*(n+1)*c*((2*n-1)/(2*(n+1))*x) - (4*n*(n-1)+2*n)*c*y =
    2*n*(2*n-1)*c*(x-y) := by
  field_simp
  ring

theorem kernelStep (n p : ℝ) (h : 0 < 2*n-1) (k : 0 < 2*n-2*p-1) :
    1/(2*n-2*p-1) - 1/(2*n-1) =
      2*p/((2*n-1)*(2*n-2*p-1)) := by
  generalize hu : 2*n-2*p-1 = u at *
  generalize hv : 2*n-1 = v at *
  have hp : v-u=2*p := by linarith
  rw [← hp]
  field_simp

theorem averageUpper (w f : ℕ → ℝ) (n : ℕ) (b : ℝ)
    (hw : ∀ i < n, 0 ≤ w i) (hf : ∀ i < n, f i ≤ b) :
    ∑ i ∈ range n, w i * f i ≤ (∑ i ∈ range n, w i)*b := by
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (hf i (mem_range.mp hi)) (hw i (mem_range.mp hi))

theorem thirdOrder (s d a c t u v r : ℝ) (hv : 0 < v) (hr : c < r) (hn : r < 0) :
    0 < (s-d*t+a*u-r*v)-s+d*t-a*u ∧
    (s-d*t+a*u-r*v)-s+d*t-a*u < -c*v := by
  constructor <;> nlinarith

theorem gainUpper (n a r : ℝ) (h : 22 ≤ n) (hr : r < -8/10)
    (hb : -9/1000 < a) :
    a*(1-5/(2*n)) < a-r/(6*(2*n-7)) := by
  have f : 0 < 2*n-7 := by linarith
  have p : 0 < n := by linarith
  field_simp
  nlinarith [mul_lt_mul_of_pos_right hb f, mul_lt_mul_of_pos_right hr p]

theorem correctionRatio (n : ℝ) (h : 12 ≤ n) :
    2*n*(2*n-3)/(8*(2*n-3)*(2*n-5)) = (1/8)*(2*n/(2*n-5)) := by
  have g : 0 < 2*n-3 := by linarith
  have v : 0 < 2*n-5 := by linarith
  field_simp

theorem cutoff (n p : ℝ) (hp : 1 ≤ p) (hn : 400*p ≤ n) :
    (2*p-1)/((2*n-2*p-1)*(17689/16384-1)^2) < 1/2 := by
  have h : 0 < 2*n-2*p-1 := by linarith
  apply (div_lt_iff₀ (by positivity : 0 < (2*n-2*p-1)*(17689/16384-1)^2)).2
  linarith

#print axioms transferChain
#print axioms kernelStep
#print axioms averageUpper
#print axioms thirdOrder
#print axioms gainUpper
#print axioms correctionRatio
#print axioms cutoff

end Filter105.Remainder105
end
