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
namespace Filter106.Projection106
set_option maxHeartbeats 2000000

theorem fixedRow (a b x y c : ℝ) (hc : c ≠ 0) (h : a*x+b*y=c) :
    a/(2*c)*x+b/(2*c)*y=1/2 := by field_simp; linarith

theorem stationarity (a b c u v f g : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a*u + f = 0) (h2 : c*u+b*v+g=0) :
    u = -f/a ∧ v = (c*f-a*g)/(a*b) := by
  constructor
  · field_simp; linarith
  · field_simp
    linear_combination a*h2 - c*h1

theorem degreeShift (x b n : ℝ) (hx : 0 ≤ x) (hn : 1 ≤ n) 
    (h : n*x ≤ b) : x ≤ b := by nlinarith

theorem normalization (q c v u : ℝ) (hq : 0 < q) (hn : 0 < c)
    (h : q*c*v ≤ u) : v ≤ (u/c)/q := by
  apply (le_div_iff₀ hq).2
  apply (le_div_iff₀ hn).2
  convert h using 1
  ring

theorem normalizedMass (a : ℕ → ℝ) (m : ℕ) (b : ℝ)
    (h : ∀ j < m, a j ≤ b*((1/2:ℝ)^j)) (hb : 0 ≤ b) :
    ∑ j ∈ range m, a j ≤ 2*b := by
  have hh : ∑ j ∈ range m, b*((1/2:ℝ)^j) = 2*b*(1-(1/2:ℝ)^m) := by
    clear h
    induction m with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  apply le_trans (sum_le_sum (fun j hj => h j (mem_range.mp hj)))
  rw [hh]
  nlinarith [mul_nonneg hb (by positivity : 0 ≤ (1/2:ℝ)^m)]

theorem extremalTerm (p j n : ℝ) (hn : 0 < n) (hp : 0 < p) (hj : n ≤ p*j) :
    1/j^2 ≤ p^2/n^2 := by
  have h : 0 < j := by nlinarith
  field_simp
  nlinarith [sq_nonneg (p*j-n),mul_le_mul_of_nonneg_left hj hn.le]

theorem productTail (r q n : ℝ) (h : r*q^2 < 1)
    (hn : 0 ≤ n) : r*q*(q*n) ≤ n := by nlinarith [mul_le_mul_of_nonneg_right h.le hn]

#print axioms fixedRow
#print axioms stationarity
#print axioms degreeShift
#print axioms normalization
#print axioms normalizedMass
#print axioms extremalTerm
#print axioms productTail

end Filter106.Projection106
end
