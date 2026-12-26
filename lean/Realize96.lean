import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter96.Realize96
open Finset
set_option maxHeartbeats 1200000

def step (a : ℝ) (x : ℤ → ℝ) (i : ℤ) := x (i+1) - a*x i

theorem commute (a b : ℝ) (x : ℤ → ℝ) (i : ℤ) :
    step a (step b x) i = step b (step a x) i := by unfold step; ring

theorem annConstant (x : ℤ → ℝ) (c : ℝ) :
    step 1 (fun i => x i + c) = step 1 x := by
  funext i
  unfold step
  ring

theorem force (x y : ℤ → ℝ) (a : ℝ) (i : ℤ) (h : step a y i = -step a x i) :
    step a (fun j => x j+y j) i = 0 := by
  unfold step at *
  linarith

theorem weightedShift (R a u v w : ℝ) :
    R*(w*v) - a*(w*u) = w*(R*v-a*u) := by ring

theorem reverseStep (a R u v b H : ℝ) (hR : 0 ≤ R)
   (ha : R < |a|) (hu : |R*v-a*u| ≤ b) (hv : |v| ≤ H)
   (hgap : b ≤ (|a|-R)*H) : |u| ≤ H := by
  have t := abs_sub (R*v) (R*v-a*u)
  rw [sub_sub_cancel, abs_mul, abs_mul, abs_of_nonneg hR] at t
  apply le_of_mul_le_mul_left _ (lt_of_le_of_lt hR ha)
  nlinarith [mul_le_mul_of_nonneg_left hv hR]

theorem forwardStep (a R u v b H : ℝ)
   (ha : |a| < R) (hu : |R*v-a*u| ≤ b) (hv : |u| ≤ H)
   (hgap : b ≤ (R-|a|)*H) : |v| ≤ H := by
  have hR := lt_of_le_of_lt (abs_nonneg a) ha
  have t := abs_add_le (R*v-a*u) (a*u)
  rw [sub_add_cancel, abs_mul, abs_mul, abs_of_pos hR] at t
  apply le_of_mul_le_mul_left _ hR
  nlinarith [mul_le_mul_of_nonneg_left hv (abs_nonneg a)]

theorem shiftZero {ι : Type*} [Fintype ι] (q : ι → ℝ) (x : ι → ℝ) (c : ℝ)
    (hz : ∑ i, q i = 0) :
    ∑ i, q i*(x i+c) = ∑ i, q i*x i := by
  simp_rw [mul_add]
  rw [sum_add_distrib, ← sum_mul, hz, zero_mul, add_zero]

theorem boundedCorrection (x y c h : ℝ) (hc : |c| ≤ h) (hy : |y| ≤ h) :
    |x+y-c-x| ≤ 2*h := by
  rw [show x+y-c-x=y-c by ring]
  linarith [abs_sub y c]

#print axioms commute
#print axioms annConstant
#print axioms force
#print axioms weightedShift
#print axioms reverseStep
#print axioms forwardStep
#print axioms shiftZero
#print axioms boundedCorrection

end Filter96.Realize96
end
