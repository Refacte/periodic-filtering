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
namespace Filter105.Divergence105
set_option maxHeartbeats 2000000

theorem shiftedCoordinate (h E u : ℝ) (hz : h ≠ 0) (h₁ : u-1 ≠ 0)
    :
    (h/(u-1))/(E+((E-1)/h)*(h/(u-1))) = h/(E*u-1) := by
  have q : E+((E-1)/h)*(h/(u-1))=(E*u-1)/(u-1) := by field_simp; ring
  rw [q]; field_simp

theorem quadraticFold (z w : ℝ) : 2*z-z^2=w ↔ (1-z)^2=1-w := by
  constructor <;> intro h <;> linarith

theorem stationaryRoot (x h : ℝ) (hh : 0 < h) :
    1/(1-x/h) = h/(h-x) := by
  have e : 1-x/h=(h-x)/h := by field_simp
  rw [e]; field_simp

theorem contractingGraph (q r : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    q+ r*(∑ j ∈ range n, r^j*v (j+1)) =
    ∑ j ∈ range (n+1), r^j*v j + q - v 0 := by
  rw [sum_range_succ', pow_zero, mul_sum]
  have a : (∑ j ∈ range n, r*(r^j*v (j+1))) =
      ∑ j ∈ range n, r^(j+1)*v (j+1) := by
    apply sum_congr rfl
    intro i hi
    rw [pow_succ]; ring
  rw [a]; ring

theorem factorialProduct (k m : ℕ) :
    k.factorial*m.factorial ≤ (k+m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, ← Nat.add_assoc, Nat.factorial_succ]
    calc
      _ = (m+1)*(k.factorial*m.factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

theorem inverseMoment (x : ℝ) (hx : 0 < x) (k j : ℕ) :
    1/(x+(j:ℝ))^(k+1) ≤ 1/x^(k+1) := by
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hx.le (by simp) _)

theorem poleContradiction (main err : ℝ) (he : |err| < |main|) :
    main + err ≠ 0 := by
  intro h
  have g : err = -main := by linarith
  rw [g,abs_neg] at he
  exact lt_irrefl _ he

theorem signPair (x y d : ℝ) (h : x=y+d) (hd : |d| < |y|) :
    x*y > 0 := by
  rcases lt_or_ge y 0 with g|g
  · rw [abs_of_neg g, abs_lt] at hd
    exact mul_pos_of_neg_of_neg (by linarith) g
  · rw [abs_of_nonneg g,abs_lt] at hd
    exact mul_pos (by linarith) (by linarith)

#print axioms shiftedCoordinate
#print axioms quadraticFold
#print axioms stationaryRoot
#print axioms contractingGraph
#print axioms factorialProduct
#print axioms inverseMoment
#print axioms poleContradiction
#print axioms signPair

end Filter105.Divergence105
end
