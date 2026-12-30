import DividedWeights
import DividedIteration
namespace Periodic.DividedPrimitive
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedKernel Periodic.DividedIteration
open Periodic.DividedWeights

def value (m : ℕ) (q : Index → ℝ) (x v : ℝ) :=
  ∑ a ∈ box m, q a * power a x v

def P (m : ℕ) (q : Index → ℝ) (x v : ℝ) :=
  ∑ a ∈ box m, (q a / (a.1+1:ℝ))*x^(a.1+1)*v^a.2

theorem zero (m : ℕ) (q : Index → ℝ) (v : ℝ) : P m q 0 v = 0 := by
  simp [P]

theorem weighted {m t : ℕ} (ht : 2*m ≤ t) (q : Index → ℝ) (x v : ℝ) :
    value t (transform (box m) K q) x v =
    ∑ a ∈ box m, ∑ k ∈ range a.1,
      q a * DividedColumn.entry a.1 (k+1) x ((x^2+v)/2) * v^a.2 := by
  simp only [value,transform,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  simp only [mul_assoc,← mul_sum]
  rw [evaluate_power a (box t) x v (closure ha ht)]

theorem primitive {m t : ℕ} (ht : 2*m ≤ t) (q : Index → ℝ) (x v : ℝ) :
    P m q (x+(x^2+v)/2) v - P m q x v =
    ((x^2+v)/2)*(value m q x v + value t (transform (box m) K q) x v) := by
  rw [weighted ht, P, P, ← sum_sub_distrib, value, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [DividedColumn.column]
  simp [power,mul_assoc]

#print axioms zero
#print axioms weighted
#print axioms primitive
end
end Periodic.DividedPrimitive
