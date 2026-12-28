import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace Filter108.Terminal108
set_option maxHeartbeats 2000000

theorem contraction (q b x y z : ℝ) (hq : 0 ≤ q)
    (h : x ≤ b+q*y) (hg : y ≤ z) : x ≤ b+q*z := by
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hg hq) _)

theorem productStep (a b q t E : ℝ) (ha : 0 ≤ a)
    (hb : b ≤ q) (ht : 0 ≤ t) (h : a ≤ E) :
    a*b*t ≤ E*q*t ∨ b < 0 := by
  by_cases hh : b < 0
  · exact Or.inr hh
  left
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h hb (le_of_not_gt hh) (ha.trans h)) ht

theorem translate (d x c v e : ℝ) (hc : c ≠ 0)
    (h : c*x+e=d*v) : x-d*v/c = -e/c := by
  field_simp
  linear_combination h

theorem diskInside (d D K M e : ℝ) (hk : 0 < K) (hm : 0 < M)
    (h : d < (D-e)/(K*M)) : K*M*d+e < D := by
  rw [lt_div_iff₀ (mul_pos hk hm)] at h
  linarith

theorem diskOutside (d D K M e : ℝ) (hk : 0 < K) (hm : 0 < M)
    (h : (D+e)/(K*M) < d) : D+e < K*M*d := by
  rw [div_lt_iff₀ (mul_pos hk hm)] at h
  linarith

theorem reflect (u v a b : ℝ) :
    (u^2+v^2)*(a^2+b^2)=(u*a-v*b)^2+(u*b+v*a)^2 := by ring

theorem unitPhase (u v : ℝ) (h : u^2+v^2 ≠ 0) :
    (u^2-v^2)/(u^2+v^2)*(u^2-v^2) + (2*u*v)/(u^2+v^2)*(2*u*v)
      = u^2+v^2 := by
  field_simp
  ring

theorem reflectedCoeff (n : ℕ) (q : ℕ → ℝ) :
    (∑ j ∈ range (n+1), q j * q (n-(n-j))) =
    ∑ j ∈ range (n+1), (q j)^2 := by
  apply sum_congr rfl
  intro j hj
  have h : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.sub_sub_self h, sq]

theorem reverseTriangle (s a b e : ℝ) (hl : s ≤ a+b)
    (h : b ≤ e) : s-e ≤ a := by linarith
#print axioms contraction
#print axioms productStep
#print axioms translate
#print axioms diskInside
#print axioms diskOutside
#print axioms reflect
#print axioms unitPhase
#print axioms reflectedCoeff
#print axioms reverseTriangle

end Filter108.Terminal108
end
