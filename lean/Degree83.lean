import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter83.Degree83
set_option maxHeartbeats 1200000

open Finset

/-- Antitriangular Hankel matrices have trivial kernel, in every size. -/
theorem antiKernel (d : ℕ) (a c : ℕ → ℝ) (last : a d ≠ 0)
    (silent : ∀ j, d < j → j ≤ 2*d → a j = 0)
    (vanish : ∀ i, i ≤ d → ∑ l ∈ range (d+1), c l * a (i+l) = 0) :
    ∀ j, j ≤ d → c j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have H := vanish (d-j) (by omega)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))] at H
    · rw [Nat.sub_add_cancel hj] at H
      exact (mul_eq_zero.mp H).resolve_right last
    · intro k hk hkj
      have hl := Finset.mem_range.mp hk
      rcases lt_or_gt_of_ne hkj with hlt|hgt
      · rw [ih k hlt (by omega), zero_mul]
      · rw [silent _ (by omega) (by omega), mul_zero]

/-- The sampled cutoff law violates every monic recurrence of degree d. -/
theorem noRecurrence (d : ℕ) (a c : ℕ → ℝ) (last : a d ≠ 0)
    (silent : ∀ j, d < j → j ≤ 2*d → a j = 0) (monic : c d = 1)
    (vanish : ∀ i, i ≤ d → ∑ l ∈ range (d+1), c l * a (i+l) = 0) : False := by
  have H := antiKernel d a c last silent vanish d (le_refl d)
  rw [monic] at H
  exact one_ne_zero H

theorem threeClasses (a b c E : ℝ) (ha : a ≤ E) (hb : b ≤ E) (hc : c ≤ E) :
    a + b + c ≤ 3 * E := by linarith

theorem hybrid (a b r g e : ℝ) (h : a-b ≤ e) (k : b-r ≤ g) :
    a-r ≤ g+e := by linarith

theorem chargedWidth (large small opt penalty err : ℝ)
    (he : large-opt ≤ err) (hc : large = small+penalty) (h : opt ≤ small) :
    penalty ≤ err := by linarith

theorem neighboringTap (A d e : ℝ) (h : |d| + |e| < A) :
    0 < A-d+e ∧ 0 < A+d+e := by
  constructor <;> linarith [le_abs_self d, neg_le_abs d, neg_le_abs e]

theorem mixedBudget (A T E V : ℝ) (ha : 0 < A) (ht : 0 ≤ T)
    (he : 0 ≤ E) (hv : 0 ≤ V) (hm : V^2 ≤ A*E) :
    (T+E+V) * min 1 ((T+E+V)/A) ≤ 3*T^2/A+6*E := by
  have hp : 0 ≤ T+E+V := by linarith
  rcases le_total E A with small|large
  · apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hp)
    field_simp
    nlinarith [sq_nonneg (T-E), sq_nonneg (T-V), sq_nonneg (E-V),
      mul_le_mul_of_nonneg_left small he]
  · apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hp)
    have hv' : V ≤ E := by nlinarith [mul_le_mul_of_nonneg_right large he]
    field_simp
    nlinarith [sq_nonneg (T-A), mul_le_mul_of_nonneg_left hv' ha.le,
      mul_le_mul_of_nonneg_left large ha.le]

#print axioms antiKernel
#print axioms noRecurrence
#print axioms threeClasses
#print axioms hybrid
#print axioms chargedWidth
#print axioms neighboringTap
#print axioms mixedBudget

end Filter83.Degree83
end
