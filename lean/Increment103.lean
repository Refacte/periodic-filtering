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
namespace Filter103.Increment103
set_option maxHeartbeats 2000000

theorem stepGain (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    1+(n:ℝ)*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih hx,
      show 0 ≤ (n:ℝ)*x^2 by positivity]

theorem segment (x : ℝ) (hx : 0 < x) (i : ℕ) :
    (x+i)^7*(1+7/(x+i)) ≤ (x+(i+1:ℕ))^7 := by
  have h : 0 < x+(i:ℝ) := by positivity
  have t := stepGain (1/(x+i)) (by positivity) 7
  have p := mul_le_mul_of_nonneg_left t (pow_nonneg h.le 7)
  rw [← mul_pow] at p
  rw [show (x+i)*(1+1/(x+i))=x+i+1 by field_simp] at p
  rw [Nat.cast_succ, ← add_assoc]
  norm_num at p
  convert p using 1

theorem stepDecay (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 9 ≤ n) :
    (1+7/x)/(1+1/x)^n ≤ 1-2/(x+9) := by
  have h := stepGain (1/x) (by positivity) n
  have h₁ : (9:ℝ) ≤ n := by exact_mod_cast hn
  have t : 1+9/x ≤ (1+1/x)^n := by
    apply le_trans _ h
    rw [div_eq_mul_one_div 9]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h₁ (by positivity))
  calc
    _ ≤ (1+7/x)/(1+9/x) := div_le_div_of_nonneg_left (by positivity) (by positivity) t
    _ = _ := by field_simp; ring

theorem increments (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (f (i+1)-f i) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

theorem remainder (a h x : ℝ) (j : ℕ) :
    a*(h*x)^(j+1) = h^(j+1)*(a*x^(j+1)) := by rw [mul_pow]; ring

theorem degreeGap (m j : ℕ) (h : j+10 ≤ m) :
    7+(j+1)+2 ≤ m ∧ j+1 ≤ m-8 := by omega

theorem nonresonance (n : ℕ) (hn : 5 ≤ n) (k : ℝ) (hk : k ≠ 0) :
    k*((n:ℝ)-3)/2 ≠ 0 := by
  have h : (5:ℝ) ≤ n := by exact_mod_cast hn
  exact div_ne_zero (mul_ne_zero hk (by linarith)) (by norm_num)

theorem cubicPivot (w l : ℝ) (h : w*l^2=1/2) :
    1/2-3*w*l^2 = -1 := by linarith


#print axioms stepGain
#print axioms segment
#print axioms stepDecay
#print axioms increments
#print axioms remainder
#print axioms degreeGap
#print axioms nonresonance
#print axioms cubicPivot

end Filter103.Increment103
end
