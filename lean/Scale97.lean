import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Filter97.Scale97
set_option maxHeartbeats 1600000

theorem exponent (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (i+j-1)/2 = (i-1)/2 + (j-1)/2 +
     (if (i+j)%2=1 ∨ i%2=0 then 1 else 0) := by
  split <;> omega

theorem factorization (z r a B x : ℝ) (hz : z ≠ 0)
    (hr : 1+B*z+r*z^2=0) :
    a*(1+B*x+r*x^2) = a*(1-x/z)*(1-r*z*x) := by
  field_simp
  nlinarith [congrArg (fun v : ℝ => a*x*v) hr]

theorem pairedPowers (x : ℝ) (m : ℕ) :
    1-x^(2*m) = (1-x^2)*∑ j ∈ range m, x^(2*j) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_succ, pow_add, mul_add, ← ih]
    ring

theorem row (u v x r p q : ℝ) :
    (1-x)*2*(v*q*(1-v+r*v*x)-u*p*(1-u+r*u*x))+
      2*x*(q*(1-v+r*v*x)-p*(1-u+r*u*x)) =
    2*(q*v*(1-v)-p*u*(1-u))*(1+r*x^2)+
    2*x*(q*((1-v)^2+r*v^2)-p*((1-u)^2+r*u^2)) := by ring

theorem invError (a v : ℝ) (ha : a ≠ 0) :
    1/a=v+(1-a*v)/a := by field_simp; ring

theorem rootError (a v : ℝ) (ha : a+v ≠ 0) :
    a=v+(a^2-v^2)/(a+v) := by field_simp; ring

theorem fixedGap (b d k : ℕ) (hd : d < k) : 2*d*b+2*b ≤ 2*k*b := by
  have h := Nat.mul_le_mul_right (2*b) (show d+1 ≤ k by omega)
  nlinarith

#print axioms exponent
#print axioms factorization
#print axioms pairedPowers
#print axioms row
#print axioms invError
#print axioms rootError
#print axioms fixedGap

end Filter97.Scale97
end
