import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter95.Hankel95
open Finset
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι]

def mass (v : ι → ℝ) := ∑ i, |v i|
def row (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) := ∑ j, A i j * x j

theorem rowBound (A : ι → ι → ℝ) (x : ι → ℝ) {b : ℝ}
    (hx : ∀ j, |x j| ≤ b) (i : ι) :
    |row A x i| ≤ mass (A i) * b := by
  unfold row mass
  rw [sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

theorem congruenceBound (W E : ι → ι → ℝ) (x : ι → ℝ) (b : ℝ)
    (hx : ∀ j, |x j| ≤ 1) (he : ∀ j k, |E j k| ≤ b) (hb : 0 ≤ b) (i : ι) :
    |row W (row E (row (fun j k => W k j) x)) i| ≤
      (∑ j, mass (W j))^2 * b := by
  let L := ∑ j, mass (W j)
  have h0 : ∀ j, 0 ≤ mass (W j) := fun _ => sum_nonneg fun _ _ => abs_nonneg _
  have hL : 0 ≤ L := sum_nonneg fun j _ => h0 j
  have ht : mass (row (fun j k => W k j) x) ≤ L := by
    unfold mass
    apply le_trans (sum_le_sum fun j _ => rowBound (fun j k => W k j) x hx j)
    simp only [mul_one, mass]
    exact le_of_eq (sum_comm)
  have hmid : ∀ j, |row E (row (fun j k => W k j) x) j| ≤ L * b := by
    intro j
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hb)
    unfold row mass
    rw [sum_mul]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun k _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (he j k) (abs_nonneg _)
  refine (rowBound W _ hmid i).trans ?_
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun j => mass (W j))
    (fun j _ => h0 j) (mem_univ i)) (mul_nonneg hL hb)

theorem rankBarrier (W E T : ι → ι → ℝ) (x c : ι → ℝ) (b a : ℝ)
    (hx : ∀ j, |x j| ≤ 1) (he : ∀ j k, |E j k| ≤ b) (hb : 0 ≤ b)
    (i : ι) (hi : |x i| = 1) (hc : a ≤ |c i|) (ht : mass (T i) ≤ a/2)
    (hk : c i * x i + row T x i = row W (row E (row (fun j k => W k j) x)) i) :
    a/2 ≤ (∑ j, mass (W j))^2 * b := by
  have hv := congruenceBound W E x b hx he hb i
  rw [← hk] at hv
  have h := abs_sub (c i * x i + row T x i) (row T x i)
  rw [add_sub_cancel_right, abs_mul, hi, mul_one] at h
  linarith [rowBound T x hx i]

theorem residualGap {a x y : ℝ} (hx : a ≤ |x|) (hy : |y| ≤ a/2) :
    a/2 ≤ |x+y| := by
  have h := abs_sub (x+y) y
  rw [add_sub_cancel_right] at h
  linarith

theorem shiftedSquare (n j : ℝ) :
    2*(n-j)*(n-j-1) + 4*j*(n-j) = 2*n^2 - 2*n - 2*j^2 + 2*j := by ring

#print axioms rowBound
#print axioms congruenceBound
#print axioms rankBarrier
#print axioms residualGap
#print axioms shiftedSquare

end Filter95.Hankel95
end
