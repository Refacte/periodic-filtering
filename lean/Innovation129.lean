import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Filter129.Innovation
noncomputable def negpart (x : ℝ) := max 0 (-x)
noncomputable def debit (x r : ℕ → ℝ) (i : ℕ) :=
  negpart (x (i+1)-r i*x i)^2/(1-(r i)^2)

theorem monotone {x y : ℝ} (h : x ≤ y) : negpart y ≤ negpart x :=
  max_le_max le_rfl (neg_le_neg h)

theorem step (x y r : ℝ) (hr : 0 ≤ r) (hs : r < 1) :
    negpart y ^ 2 ≤ negpart x ^ 2 + negpart (y-r*x)^2/(1-r^2) := by
  let p := negpart x
  let e := negpart (y-r*x)
  have h : negpart y ≤ r*p+e := by
    have ht : 0 ≤ p := le_max_left _ _
    have he : 0 ≤ e := le_max_left _ _
    apply max_le (add_nonneg (mul_nonneg hr ht) he)
    have hz : -x ≤ p := le_max_right _ _
    have hw : -(y-r*x) ≤ e := le_max_right _ _
    nlinarith
  apply (pow_le_pow_left₀ (show 0 ≤ negpart y from le_max_left _ _) h 2).trans
  have hv : 0 < 1-r^2 := by nlinarith
  change (r*p+e)^2 ≤ p^2+e^2/(1-r^2)
  rw [← sub_le_iff_le_add', le_div_iff₀ hv]
  nlinarith [sq_nonneg ((1-r^2)*p-r*e)]

open Finset
theorem iteration (x r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, r i < 1)
    (n : ℕ) : negpart (x n)^2 ≤ negpart (x 0)^2 +
        ∑ i ∈ range n, debit x r i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc]
    exact (step (x n) (x (n+1)) (r n) (hr n) (hs n)).trans
      (add_le_add_left ih _)

theorem test (x r R : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, r i < 1)
    (hR : ∀ i, 1 < R i)
    (hb : ∀ n, negpart (x 0)^2 + ∑ i ∈ range n, debit x r i ≤ 1)
    (n : ℕ) : 0 < x n + R n := by
  have h := (iteration x r hr hs n).trans (hb n)
  have ht : -(x n) ≤ negpart (x n) := le_max_right _ _
  nlinarith [hR n]

theorem cut_cancel (x y r u v : ℝ) (h : r*u ≤ v) :
    negpart (y+v-r*(x+u)) ≤ negpart (y-r*x) := by
  apply monotone
  linarith

theorem weight (m : ℝ) (hm : 249 ≤ m) :
    0 < (m-20)/(m+4) ∧ (m-20)/(m+4) < 1 ∧
    (m-20)/(m+4) ≤ (m-12)*(m-13)/(m*(m-1)) := by
  have h : 0 < m+4 := by linarith
  refine ⟨div_pos (by linarith) h,(div_lt_one h).mpr (by linarith),?_⟩
  rw [div_le_div_iff₀ h (mul_pos (by linarith) (by linarith))]
  linarith

#print axioms monotone
#print axioms step
#print axioms iteration
#print axioms test
#print axioms cut_cancel
#print axioms weight
end Filter129.Innovation
