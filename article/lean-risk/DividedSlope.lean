import Mathlib.Analysis.Calculus.Deriv.Mul
import DividedPrimitive
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
namespace Periodic.DividedSlope
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedWeights Periodic.DividedPrimitive

theorem single (q : ℝ) (i j : ℕ) (x v : ℝ) : HasDerivAt
    (fun z : ℝ => (q / (i+1:ℝ))*z^(i+1)*v^j) (q*x^i*v^j) x := by
  have h := ((hasDerivAt_pow (i+1) x).const_mul (q / (i+1:ℝ))).mul_const (v^j)
  simp only [Nat.cast_add, Nat.cast_one,Nat.add_sub_cancel] at h
  convert h using 1
  field_simp

theorem derivative (m : ℕ) (q : Index → ℝ) (x v : ℝ) :
    HasDerivAt (fun z : ℝ => P m q z v) (value m q x v) x := by
  unfold P value power
  simp only [← mul_assoc]
  exact HasDerivAt.fun_sum (fun a _ => single (q a) a.1 a.2 x v)

#print axioms single
#print axioms derivative
end
end Periodic.DividedSlope
