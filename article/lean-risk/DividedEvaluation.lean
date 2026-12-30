import DividedSolve
namespace Periodic.DividedEvaluation
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedWeights Periodic.DividedSolve Periodic.DividedSize

theorem small {x v r : ℝ} (hx : |x| ≤ r) (hv : |v| ≤ r^2) (b : Index) :
    |power b x v| ≤ r^wt b := by
  rw [power,abs_mul,abs_pow,abs_pow, wt,pow_add,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
    (pow_le_pow_left₀ (abs_nonneg _) hv _) (by positivity)
    (pow_nonneg ((abs_nonneg _).trans hx) _)

theorem gain {x v r θ : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hu : θ ≤ 1)
    (hx : |x| ≤ θ*r) (hv : |v| ≤ (θ*r)^2) (m : ℕ) (A : Index → ℝ) (b : Index) :
    |D m A b * power b x v| ≤ θ^m * (|D m A b| * rad r b) := by
  by_cases h : wt b < m
  · simp [support _ _ _ h]
  rw [abs_mul,mul_left_comm (θ^m)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (small hx hv b).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ hu (le_of_not_gt h)) (pow_nonneg hr _)

theorem uniform {m t : ℕ} {x v r θ : ℝ} (hr : 0 ≤ r) (hm : m*r ≤ (1:ℝ)) (ht : 2*m ≤ t)
    (A : Index → ℝ) (ha : size (box t) (rad r) A ≤ 43)
    (hθ : 0 ≤ θ) (hu : θ ≤ 1) (hx : |x| ≤ θ*r) (hv : |v| ≤ (θ*r)^2) :
    |∑ b ∈ box t, D m A b * power b x v| ≤ θ^m * 172 := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun b _ => gain hr hθ hu hx hv m A b)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (solve hr hm ht A ha).2 (pow_nonneg hθ _)

#print axioms small
#print axioms gain
#print axioms uniform
end
end Periodic.DividedEvaluation
