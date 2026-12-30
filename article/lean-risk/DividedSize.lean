import DividedIteration
namespace Periodic.DividedSize
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedIteration
variable {ι : Type} (S T : Finset ι) (p : ι → ℝ)

def size (U : Finset ι) (r q : ι → ℝ) := ∑ a ∈ U, |q a| * r a

theorem monotone (hp : ∀ b, 0 ≤ p b) (hst : S ⊆ T)
    (x y : ι → ℝ) (h : ∀ b ∈ S, |x b| ≤ |y b|) :
    size S p x ≤ size T p y := by
  refine (sum_le_sum (fun b hb => mul_le_mul_of_nonneg_right (h b hb) (hp b))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg hst (fun b _ _ => mul_nonneg (abs_nonneg _) (hp b))

theorem difference (hp : ∀ b, 0 ≤ p b) (x y : ι → ℝ) :
    size T p (fun b => x b - y b) ≤ size T p x + size T p y := by
  unfold size
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (hp _)

theorem apply_kernel (hp : ∀ b, 0 ≤ p b) (K : ι → ι → ℝ)
    (hk : ∀ a b, 0 ≤ K a b)
    (h : ∀ a ∈ S, ∑ b ∈ T, K a b * p b ≤ (3/4)*p a)
    (q : ι → ℝ) :
    size T p (transform S K q) ≤ (3/4) * size S p q := by
  calc
    _ ≤ ∑ b ∈ T, ∑ a ∈ S, |q a| * (K a b * p b) := by
      apply sum_le_sum
      intro b _
      unfold transform
      apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (hp b)).trans
      rw [sum_mul]
      apply sum_le_sum
      intro a _
      rw [abs_mul,abs_of_nonneg (hk a b),mul_assoc]
    _ ≤ _ := by
      rw [sum_comm, size, mul_sum]
      apply sum_le_sum
      intro a ha
      rw [← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h a ha) (abs_nonneg _)

#print axioms monotone
#print axioms difference
#print axioms apply_kernel
end
end Periodic.DividedSize
