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
namespace Filter104.Transfer104
set_option maxHeartbeats 2000000

theorem coefficientRatio (n k : ℝ) (hk : 1 ≤ k) (hn : k < n) :
    0 < 2*(n-k)/(2*n-k-1) ∧ 2*(n-k)/(2*n-k-1) ≤ 1 := by
  have d : 0 < 2*n-k-1 := by linarith
  constructor
  · exact div_pos (by linarith) d
  · apply (div_le_iff₀ d).2
    linarith

theorem prefixIdentity (w S : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, w i*(S (i+1)-S i)) =
    (∑ i ∈ range n, (w i-w (i+1))*S (i+1)) + w n*S n - w 0*S 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

theorem mass (w : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (w i-w (i+1)) = w 0-w n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem weightedPrefix (w S : ℕ → ℝ) (n : ℕ) (a : ℝ)
    (h0 : S 0 = 0) (hn : w n = 0)
    (hw : ∀ i < n, w (i+1) ≤ w i) (hs : ∀ i < n, a ≤ S (i+1)) :
    w 0*a ≤ ∑ i ∈ range n, w i*(S (i+1)-S i) := by
  rw [prefixIdentity, hn, h0, zero_mul, mul_zero, add_zero, sub_zero]
  have m := mass w n
  rw [hn,sub_zero] at m
  rw [← m, sum_mul]
  apply sum_le_sum
  intro i hi
  have g := mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (hs i g) (sub_nonneg.mpr (hw i g))

theorem allSigns (w S : ℕ → ℝ) (n : ℕ) (a R A : ℝ)
    (h0 : S 0 = 0) (hn : w n = 0) (hp : 0 < w 0)
    (hw : ∀ i < n, w (i+1) ≤ w i) (hs : ∀ i < n, a ≤ S (i+1))
    (ha : 0 < a) (hr : 0 < R)
    (h : R^n*((-1)^n*A)=∑ i ∈ range n, w i*(S (i+1)-S i)) :
    0 < (-1)^n*A := by
  have g := weightedPrefix w S n a h0 hn hw hs
  rw [← h] at g
  have z := lt_of_lt_of_le (mul_pos hp ha) g
  exact pos_of_mul_pos_right z (pow_nonneg hr.le n)

theorem deltaFactor (n k : ℝ) :
    n*(2*n-k)*(2*n-k+1) - (n-k+1)*(2*n-1)*(2*n)
    = n*(k-1)*(k-2) := by ring

theorem telescopeStep (n : ℝ) (hn : 2 ≤ n) :
    1/((2*n-3)*(2*n-1)) = 1/(2*(2*n-3))-1/(2*(2*n-1)) := by
  have a : 0 < 2*n-3 := by linarith
  have b : 0 < 2*n-1 := by linarith
  field_simp
  ring

theorem sharpRatio (n : ℝ) (h : 11 ≤ n) :
    (34/1000)/((24/100)*(2*n-5)*(2*n-3)) < 3/((n+1)*(2*n-3)) := by
  have a : 0 < 2*n-5 := by linarith
  have b : 0 < 2*n-3 := by linarith
  have c : 0 < n+1 := by linarith
  field_simp
  nlinarith

theorem convexity (u v w c d : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h : v ≤ w) (hc : 0 < c) (hd : 0 < d)
    (hgap : v/u < d/c) : c*v^2 < d*u*w := by
  have a := (div_lt_div_iff₀ hu hc).mp hgap
  nlinarith [mul_lt_mul_of_pos_right a hv,
    mul_le_mul_of_nonneg_left h (mul_pos hd hu).le]

#print axioms coefficientRatio
#print axioms prefixIdentity
#print axioms mass
#print axioms weightedPrefix
#print axioms allSigns
#print axioms deltaFactor
#print axioms telescopeStep
#print axioms sharpRatio
#print axioms convexity

end Filter104.Transfer104
end
