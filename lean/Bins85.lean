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
namespace Filter85.Bins85
set_option maxHeartbeats 1200000

open Finset
def curvature (p : ℕ → ℝ) (i : ℕ) := p i - 2*p (i+1) + p (i+2)

theorem firstMoment (p : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (i+1:ℝ)*curvature p i =
      p 0 - (n+1:ℝ)*p n + n*p (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    unfold curvature
    ring

/-- Twice the discrete chord excess over n+1 consecutive ages. -/
theorem binIdentity (p : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (i+1:ℝ)*(n-i:ℝ)*curvature p i =
      (n+2:ℝ)*p 0+n*p (n+1)-2*∑ j ∈ range (n+1), p j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ i ∈ range (n+1), (i+1:ℝ)*(n-i:ℝ)*curvature p i =
        (n+2:ℝ)*p 0+n*p (n+1)-2*∑ j ∈ range (n+1), p j := by
      rw [sum_range_succ, ih]
      ring
    have k := firstMoment p (n+1)
    have split : ∑ i ∈ range (n+1), (i+1:ℝ)*((n+1:ℕ)-i:ℝ)*curvature p i =
        (∑ i ∈ range (n+1), (i+1:ℝ)*(n-i:ℝ)*curvature p i) +
        ∑ i ∈ range (n+1), (i+1:ℝ)*curvature p i := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [Nat.cast_succ]
      ring
    rw [split, h, k, sum_range_succ p (n+1), Nat.cast_succ]
    ring

theorem abel (w d : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, w (i+1)*(d i-d (i+1)) =
    (∑ i ∈ range n, (w (i+1)-w i)*d i) + w 0*d 0 - w n*d n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

theorem transfer (w d e : ℕ → ℝ) (n : ℕ) (hw : w 0=0)
    (hd : d n=0) (he : e n=0)
    (hm : ∀ i < n, w i ≤ w (i+1)) (h : ∀ i < n, d i ≤ e i) :
    ∑ i ∈ range n, w (i+1)*(d i-d (i+1)) ≤
    ∑ i ∈ range n, w (i+1)*(e i-e (i+1)) := by
  rw [abel, abel, hd, he, hw]
  simp only [zero_mul, mul_zero, sub_zero, add_zero]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (mem_range.mp hi))
    (sub_nonneg.mpr (hm i (mem_range.mp hi)))

theorem clamp (r z : ℝ) :
    max 0 (r-z)+min r z = r := by
  rcases le_total r z with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left h, zero_add]
  · rw [max_eq_right (sub_nonneg.mpr h), min_eq_right h, sub_add_cancel]

theorem moment65 {z : ℝ} (ha : 1/2 ≤ z) (hb : z ≤ 1) :
    1+4*z+12*z^2+24*z^3+24*z^4 ≤ 65*z^2 := by
  have h : 0 ≤ (1-z)*(24*z^3+48*z^2-5*z-1) := by
    have h2 := mul_nonneg (show 0 ≤ z-1/2 by linarith) (show 0 ≤ z by linarith)
    have h3 := mul_nonneg (sq_nonneg z) (show 0 ≤ z by linarith)
    exact mul_nonneg (by linarith) (by nlinarith)
  nlinarith

theorem loss {X A V U W K : ℝ}
    (h : K*(U-A) ≤ 260*W) (ha : K*(A-X) ≤ 6*W) (hv : K*V ≤ 6*W) :
    K*(U+V-X) ≤ 272*W := by
  linarith

#print axioms firstMoment
#print axioms binIdentity
#print axioms abel
#print axioms transfer
#print axioms clamp
#print axioms moment65
#print axioms loss

end Filter85.Bins85
end
