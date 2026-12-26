import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter95.Moment95
open Finset
set_option maxHeartbeats 1000000

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def oneNorm (p : ι → ℝ) : ℝ := ∑ i, |p i|
def quadratic (M : ι → ι → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * M i j * p j

/- The rows of L are the coefficient vectors of cardinal polynomials.
The entries of v are the interpolated polynomial's nodal values. -/
theorem reconstruction (p : ι → ℝ) (L : κ → ι → ℝ) (v : κ → ℝ)
    (hp : ∀ i, p i = ∑ j, v j * L j i) :
    oneNorm p ≤ ∑ j, |v j| * oneNorm (L j) := by
  unfold oneNorm
  simp only [mul_sum]
  rw [sum_comm (f := fun j i => |v j| * |L j i|)]
  refine sum_le_sum fun i _ => ?_
  rw [hp i]
  simpa only [abs_mul] using abs_sum_le_sum_abs (fun j => v j * L j i) univ

/- a j is the positive square root of the jth mass. -/
theorem weightedInterpolation (p : ι → ℝ) (L : κ → ι → ℝ) (v a : κ → ℝ)
    (ha : ∀ j, 0 < a j) (hp : ∀ i, p i = ∑ j, v j * L j i) :
    oneNorm p ^ 2 ≤
      (∑ j, (a j)^2 * (v j)^2) * (∑ j, (oneNorm (L j) / a j)^2) := by
  have h := reconstruction p L v hp
  have ht : oneNorm p ≤ ∑ j, (a j * |v j|) * (oneNorm (L j) / a j) := by
    refine h.trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    have hn := (ha j).ne'
    field_simp
  have h0 : 0 ≤ oneNorm p := sum_nonneg fun _ _ => abs_nonneg _
  refine (pow_le_pow_left₀ h0 ht 2).trans ?_
  simpa only [mul_pow, sq_abs] using
    sum_mul_sq_le_sq_mul_sq univ (fun j => a j * |v j|) (fun j => oneNorm (L j) / a j)

theorem headIdentity (p : ι → ℝ) (H : κ → ι → ℝ) (a : κ → ℝ) :
    quadratic (fun i j => ∑ k, (a k)^2 * H k i * H k j) p =
      ∑ k, (a k)^2 * (∑ i, p i * H k i)^2 := by
  unfold quadratic
  simp only [mul_sum, sum_mul]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sq (∑ i, p i * H k i), ← mul_assoc]
  simp only [mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem rowAnnihilation (T : ι → ι → ℝ) (p : ι → ℝ)
    (ht : ∀ i, ∑ j, T i j * p j = 0) :
    quadratic T p = 0 := by
  unfold quadratic
  refine sum_eq_zero fun i _ => ?_
  simp only [mul_assoc, ← mul_sum, ht, mul_zero]

theorem entryError (M T : ι → ι → ℝ) (p : ι → ℝ) (b : ℝ)
    (he : ∀ i j, |M i j - T i j| ≤ b) :
    quadratic M p - quadratic T p ≤ b * oneNorm p ^ 2 := by
  unfold quadratic oneNorm
  rw [← sum_sub_distrib, sq, ← mul_assoc]
  simp only [← sum_sub_distrib, mul_sum, sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  calc
    _ = p i * (M i j - T i j) * p j := by ring
    _ ≤ |p i * (M i j - T i j) * p j| := le_abs_self _
    _ ≤ b * |p i| * |p j| := by
      rw [abs_mul, abs_mul, mul_comm |p i|]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (he i j) (abs_nonneg _)) (abs_nonneg _)
    _ = b * |p j| * |p i| := by ring

/- Dimension-free rank obstruction from a finite moment head. The last
hypothesis allows any remaining tail with nonnegative quadratic form. -/
theorem momentObstruction (M T : ι → ι → ℝ) (p : ι → ℝ)
    (H L : κ → ι → ℝ) (a : κ → ℝ) (b : ℝ)
    (hp : 0 < oneNorm p) (ha : ∀ j, 0 < a j)
    (he : ∀ i j, |M i j - T i j| ≤ b)
    (ht : ∀ i, ∑ j, T i j * p j = 0)
    (hi : ∀ i, p i = ∑ k, (∑ j, p j * H k j) * L k i)
    (hm : quadratic (fun i j => ∑ k, (a k)^2 * H k i * H k j) p ≤ quadratic M p) :
    1 ≤ b * ∑ k, (oneNorm (L k) / a k)^2 := by
  rw [headIdentity] at hm
  have h := weightedInterpolation p L _ a ha hi
  have ht' := entryError M T p b he
  rw [rowAnnihilation T p ht, sub_zero] at ht'
  have h0 : 0 ≤ ∑ k, (oneNorm (L k) / a k)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 := h.trans (mul_le_mul_of_nonneg_right (hm.trans ht') h0)
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [one_mul, mul_right_comm]
  exact h1

#print axioms reconstruction
#print axioms weightedInterpolation
#print axioms headIdentity
#print axioms rowAnnihilation
#print axioms entryError
#print axioms momentObstruction

end Filter95.Moment95
end
