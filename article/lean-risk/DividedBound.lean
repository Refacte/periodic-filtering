import PhaseFourier
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
namespace Periodic.DividedBound
open Finset
noncomputable section
set_option maxHeartbeats 1400000

/-- Factorial sum with the first omitted term retained. -/
theorem series (n : ℕ) :
    ∑ k ∈ range n, (1:ℝ) / (k+2).factorial ≤
      3/4 - (3/2) / (n+2).factorial := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ n ih =>
    rw [sum_range_succ]
    have h : (0:ℝ) < (n+2).factorial := by positivity
    rw [show n+1+2=n+2+1 by omega, Nat.factorial_succ (n+2), Nat.cast_mul]
    apply (add_le_add_left ih _).trans
    push_cast
    field_simp
    linarith [(Nat.cast_nonneg (α := ℝ) n)]

/-- If the distortion terms are individually bounded by the factorial
    estimates, then both the derivative polynomial and its defect are bounded. -/
theorem norms (n : ℕ) (A Q R : ℝ) (f : ℕ → ℝ)
    (ha : A ≤ 43) (hq : 0 ≤ Q)
    (h : ∀ k ∈ range n, f k ≤ (1 / ((k+2).factorial : ℝ)) * Q)
    (hp : Q ≤ A + ∑ k ∈ range n, f k)
    (hr : R ≤ A + ∑ k ∈ range n, f k) :
    Q ≤ 172 ∧ R ≤ 172 := by
  have a := sum_le_sum h
  rw [← sum_mul] at a
  have b := series n
  have hc : (0:ℝ) ≤ 3/2 / (n+2).factorial := by positivity
  have d := mul_le_mul_of_nonneg_right (b.trans (sub_le_self _ hc)) hq
  constructor <;> linarith only [ha, a, d, hp, hr]

theorem traverse (m n : ℕ) (x u : ℕ → ℝ)
    (hx : x n - x 0 ≤ 5/(10*(m:ℝ)))
    (hu : ∀ i ∈ range n, |u i| ≤ (172 / (4:ℝ)^m)*(x (i+1)-x i)) :
    |∑ i ∈ range n, u i| ≤ (172 / (4:ℝ)^m)*(5/(10*(m:ℝ))) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hu).trans
  rw [← mul_sum, sum_range_sub]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

#print axioms series
#print axioms norms
#print axioms traverse
end
end Periodic.DividedBound
