import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Filter99.Cut99
set_option maxHeartbeats 1600000

theorem liftHat (h u x y p : ℝ) :
    (h+p*x)*(u+p*y) - h*u = p*(h*y+u*x)+p^2*x*y := by ring

theorem desingularize (a b c d f p : ℝ) (hp : p ≠ 0) :
    a*((d-f*b)/p)-b*((c-f*a)/p) = (a*d-b*c)/p := by
  field_simp
  ring

theorem jump (a d m r b : ℝ) (hr : 0 < r)
    (ha : a ≤ -b) (hm : 4*m*d ≤ b*r^3) :
    a+2*m*d/r^3 ≤ -b/2 := by
  have hh : 2*m*d/r^3 ≤ b/2 := by
    apply (div_le_iff₀ (by positivity : 0 < r^3)).2
    linarith
  linarith

theorem monotoneFactor (n d : ℝ) (hn : 1 ≤ n) (hd : 3 ≤ n*d) :
    (n+1)^2 ≤ n^2*(1+d) := by
  nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ n by linarith)]

theorem cutoff (n : ℕ) (d b m : ℝ)
    (hn : 1 ≤ (n:ℝ)) (hd : 3 ≤ (n:ℝ)*d)
    (hm : 0 ≤ m)
    (h : m*n^2 < b*(1+d)^n) (k : ℕ) :
    m*((n:ℝ)+k)^2 < b*(1+d)^(n+k) := by
  have dpos : 0 < d := by by_contra! h'; nlinarith
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ (1+d) (n+k)]
    push_cast
    rw [← add_assoc]
    have h₁ := monotoneFactor ((n:ℝ)+k) d (by linarith [(show 0 ≤ (k:ℝ) by positivity)])
      (by nlinarith [show 0 ≤ (k:ℝ) by positivity])
    have h₂ := mul_le_mul_of_nonneg_left h₁ hm
    nlinarith [mul_lt_mul_of_pos_right ih (show 0 < 1+d by positivity)]
#print axioms liftHat
#print axioms desingularize
#print axioms jump
#print axioms monotoneFactor
#print axioms cutoff

end Filter99.Cut99
end
