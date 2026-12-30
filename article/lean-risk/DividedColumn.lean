import Mathlib.Data.Nat.Choose.Sum
import DividedBound
namespace Periodic.DividedColumn
noncomputable section
open Finset
set_option maxHeartbeats 1800000

/-- One derivative column of the divided difference. The kth slot
    is evaluated at an arbitrary increment d, also when d = 0. -/
def entry (i k : ℕ) (x d : ℝ) := (i.choose k : ℝ) / (k+1:ℝ) * x^(i-k) * d^k

theorem coefficient (i k : ℕ) :
    ((i+1).choose (k+1) : ℝ) = (i+1:ℝ) * i.choose k / (k+1:ℝ) := by
  apply (eq_div_iff (by positivity : (k+1:ℝ) ≠ 0)).2
  exact_mod_cast (Nat.add_one_mul_choose_eq i k).symm

theorem expand (i : ℕ) (x d : ℝ) :
    ((x+d)^(i+1) - x^(i+1))/(i+1:ℝ) =
      d * (x^i + ∑ k ∈ range i, entry i (k+1) x d) := by
  rw [add_comm x d, add_pow, sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    one_mul, add_sub_cancel_right]
  have h : x^i + ∑ k ∈ range i, entry i (k+1) x d =
      ∑ k ∈ range (i+1), entry i k x d := by
    rw [sum_range_succ', add_comm]
    simp [entry]
  rw [h, div_eq_mul_inv, sum_mul, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [coefficient, Nat.add_sub_add_right, pow_succ]
  unfold entry
  field_simp

theorem column (i j : ℕ) (q x v d : ℝ) :
    (q/(i+1:ℝ))*(x+d)^(i+1)*v^j - (q/(i+1:ℝ))*x^(i+1)*v^j =
    d * (q*x^i*v^j + ∑ k ∈ range i, q * entry i (k+1) x d * v^j) := by
  rw [← sum_mul, ← mul_sum]
  have h := congrArg (fun z : ℝ => q * z * v^j) (expand i x d)
  dsimp only at h
  convert h using 1 <;> ring

#print axioms coefficient
#print axioms expand
#print axioms column
end
end Periodic.DividedColumn
