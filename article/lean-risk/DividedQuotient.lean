import DividedBudget
import DividedSubtract
namespace Periodic.DividedQuotient
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedWeights Periodic.DividedPrimitive
open Periodic.DividedBudget Filter Topology

theorem series (E : Index → ℝ) (x v : ℝ) (t : ℕ) :
    (x^2+v)/2 * value t (quotient E) x v =
    value (t+2) E x v - value (t+2) E x (-x^2) := by
  have e : value t (quotient E) x v =
      ∑ b ∈ box t, ∑ a ∈ box (t+2), E a * (DividedSource.shell a b * power b x v) := by
    apply sum_congr rfl
    intro b hb
    rw [cutoff hb, sum_mul]
    simp only [mul_assoc]
  rw [e,sum_comm,mul_sum,value,value,← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← mul_sum,mul_left_comm,DividedSubtract.shell_sum ha, mul_sub]

theorem limit {E : Index → ℝ} {x v e : ℝ}
    (he : Tendsto (fun t => value t E x v) atTop (𝓝 e))
    (h0 : Tendsto (fun t => value t E x (-x^2)) atTop (𝓝 0)) :
    Tendsto (fun t => (x^2+v)/2 * value t (quotient E) x v) atTop (𝓝 e) := by
  have h : Tendsto (fun t : ℕ => t+2) atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_right _ 2) tendsto_id
  have p := (he.comp h).sub (h0.comp h)
  simp only [Function.comp_def,sub_zero] at p
  simp only [series]
  exact p

#print axioms series
#print axioms limit
end
end Periodic.DividedQuotient
