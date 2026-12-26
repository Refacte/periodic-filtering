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
namespace Filter106.Window106
set_option maxHeartbeats 2000000

theorem truncatedGrowth (a : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (M : ℕ) (ha : ∀ j ≥ M, a (j+1) ≤ q*a j) (k : ℕ) :
    a (M+k) ≤ q^k*a M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    exact le_trans (ha _ (Nat.le_add_right _ _)) (mul_le_mul_of_nonneg_left ih hq)

theorem tail (a : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q) (hs : q < 1)
    (M : ℕ) (ha : ∀ j ≥ M, a (j+1) ≤ q*a j) (hM : 0 ≤ a M) (k : ℕ) :
    ∑ j ∈ range k, a (M+j) ≤ a M / (1-q) := by
  have h := sum_le_sum (s:=range k) (fun j _ => truncatedGrowth a q hq M ha j)
  apply le_trans h
  apply (le_div_iff₀ (by linarith : 0 < 1-q)).2
  have ht : (∑ j ∈ range k, q^j*a M)*(1-q) = a M - q^k*a M := by
    clear h
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [ht]
  exact sub_le_self _ (mul_nonneg (pow_nonneg hq _) hM)

theorem triangular (a b c d : ℝ) :
    (a+b*c)+b*d = a+b*(c+d) := by ring

theorem shear (a d u v s : ℝ) (h : a*u ≠ d) :
    s + (a*u-d)*(-s/(a*u-d)) + v = v := by
  have hn : a*u-d ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

theorem gainLower (p e x : ℝ) (h : |p-x| ≤ e) :
    |x|-e ≤ |p| := by
  rw [abs_sub_comm] at h
  linarith [abs_sub_abs_le_abs_sub x p]

theorem radiusEstimate (r t k : ℝ) (hr : 0 < r) (ht : 0 < t)
    (hk : k ≤ r*t) : k/(r*t) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simpa)

#print axioms truncatedGrowth
#print axioms tail
#print axioms triangular
#print axioms shear
#print axioms gainLower
#print axioms radiusEstimate

end Filter106.Window106
end
