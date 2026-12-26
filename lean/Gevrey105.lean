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
namespace Filter105.Gevrey105
set_option maxHeartbeats 2000000

theorem expCost (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (n : ℕ) :
    Real.exp (-(a*x)) * x^n ≤ (n.factorial : ℝ) / a^n := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg ha.le hx) n
  have h₁ := (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp h
  rw [mul_pow] at h₁
  rw [Real.exp_neg]
  apply (le_div_iff₀ (by positivity : 0 < a^n)).2
  rw [mul_assoc, mul_comm (x^n)]
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).2 h₁

theorem splitMoment (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (n : ℕ) :
    Real.exp (-(2*a*x))*x^n ≤ Real.exp (-(a*x))*((n.factorial:ℝ)/a^n) := by
  rw [show -(2*a*x) = -(a*x) + -(a*x) by ring, Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (expCost a x ha hx n) (Real.exp_pos _).le

theorem geometric (z : ℝ) (hz : 0 ≤ z) (h : z < 1) (m : ℕ) :
    ∑ j ∈ range m, z^j ≤ 1/(1-z) := by
  induction m with
  | zero =>
    simp only [sum_range_zero]
    exact div_nonneg zero_le_one (by linarith)
  | succ m ih =>
    rw [sum_range_succ', pow_zero]
    simp only [pow_succ, ← sum_mul]
    have he : 1/(1-z)*z+1=1/(1-z) := by
      have t : 1-z ≠ 0 := by linarith
      field_simp
      ring
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_right ih hz) (le_refl 1)) he.le

theorem moments (a : ℝ) (ha : 0 < a) (n m : ℕ) :
    ∑ j ∈ range m, Real.exp (-(2*a*j))*(j:ℝ)^n ≤
      1/(1-Real.exp (-a))*((n.factorial:ℝ)/a^n) := by
  have e : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (geometric _ (Real.exp_pos _).le e m) (by positivity : 0 ≤ (n.factorial:ℝ)/a^n))
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  rw [← Real.exp_nat_mul, show (j:ℝ) * -a = -(a*j) by ring]
  exact splitMoment a _ ha (Nat.cast_nonneg j) n

theorem omittedTaylor (b h x : ℝ) (hx : 1 ≤ h*x) (hb : 0 ≤ b)
    (n : ℕ) : b*(h*x)^n ≤ b*(h*x)^(n+1) := by
  apply mul_le_mul_of_nonneg_left _ hb
  exact pow_le_pow_right₀ hx (by omega)

theorem unitTaylor (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1/2) (n : ℕ) :
    x^n/(1-x) ≤ 2*x^n := by
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  nlinarith [mul_le_mul_of_nonneg_right hh (pow_nonneg hx n)]

theorem optimalOrder (A h : ℝ) (n : ℕ) (hA : 0 ≤ A) (hh : 0 ≤ h)
    (hsmall : (n:ℝ)*A*h ≤ 1/2) : (n.factorial:ℝ)*(A*h)^n ≤ (1/2:ℝ)^n := by
  have bound : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  apply le_trans (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ (A*h)^n))
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) hsmall n

#print axioms expCost
#print axioms splitMoment
#print axioms geometric
#print axioms moments
#print axioms omittedTaylor
#print axioms unitTaylor
#print axioms optimalOrder

end Filter105.Gevrey105
end
