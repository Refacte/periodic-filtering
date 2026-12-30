import DividedSource
import DividedLimit
namespace Periodic.DividedBudget
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedWeights Periodic.DividedSource Periodic.DividedSize

def quotient (E : Index → ℝ) (b : Index) :=
  ∑ a ∈ box (wt b+3), E a * shell a b

theorem cutoff {b : Index} {t : ℕ} (hb : b ∈ box t) (E : Index → ℝ) :
    quotient E b = ∑ a ∈ box (t+2), E a * shell a b := by
  apply sum_subset
  · intro a ha
    have := inside.mp hb
    exact inside.mpr (lt_of_lt_of_le (inside.mp ha) (by omega))
  intro a _ ha
  have : wt b + 2 ≠ wt a := by
    intro e
    exact ha (inside.mpr (by omega))
  rw [DividedSource.cutoff _ _ this,mul_zero]

theorem cost {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/7) (a : Index) (t : ℕ) :
    ∑ b ∈ box t, |shell a b| * rad r b ≤ (32/9) * rad (3/4) a := by
  by_cases ha : 0 < a.2
  · apply le_trans _ (factor hr hr' a ha)
    calc
      _ ≤ ∑ b ∈ box t, ∑ k ∈ range a.2,
          |if b = site a k then 2*(-1:ℝ)^k else 0| * rad r b := by
        apply sum_le_sum
        intro b _
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg hr _)
      _ ≤ ∑ _ ∈ range a.2, 2*r^(wt a-2) := by
        rw [sum_comm]
        apply sum_le_sum
        intro k hk
        have e := degree a k (mem_range.mp hk)
        have h : wt (site a k) = wt a-2 := by omega
        by_cases i : site a k ∈ box t
        · simp [apply_ite abs,ite_mul,i,rad,h]
        · simp [apply_ite abs,ite_mul,i]
          positivity
      _ = _ := by simp
  · have h : a.2 = 0 := by omega
    simp [shell,h,rad]
    positivity

theorem budget {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/7) (E : Index → ℝ)
    (he : ∀ t, size (box t) (rad (3/4)) E ≤ 12) : DividedLimit.source r (quotient E) := by
  intro t
  calc
    _ ≤ ∑ b ∈ box t, ∑ a ∈ box (t+2), |E a| * (|shell a b| * rad r b) := by
      apply sum_le_sum
      intro b hb
      rw [cutoff hb E]
      apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg hr _)).trans
      rw [sum_mul]
      simp only [abs_mul,mul_assoc,rad,le_refl]
    _ ≤ (32/9)*size (box (t+2)) (rad (3/4)) E := by
      rw [sum_comm,size,mul_sum]
      apply sum_le_sum
      intro a _
      rw [← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (cost hr hr' a t) (abs_nonneg _)
    _ ≤ 43 := by linarith only [he (t+2)]

#print axioms cutoff
#print axioms cost
#print axioms budget
end
end Periodic.DividedBudget
