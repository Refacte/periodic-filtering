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
namespace Filter102.Subtract102
set_option maxHeartbeats 2000000

theorem oddPrimitive (C : ℕ → ℝ)
    (h : ∀ m : ℕ, 2*((m:ℝ)+1)*C (m+1) = (2*(m:ℝ)+1)*C m) (n : ℕ) :
    ∑ i ∈ range n, C i = 2*(n:ℝ)*C n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, h n]
    ring

theorem discreteParts (A f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, (A (j+1)-A j)*f j =
    A n*f n-A 0*f 0+∑ j ∈ range n, A (j+1)*(f j-f (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    ring

theorem parityFold (p a b : ℝ) (hp : p^2=1) :
    p*(b+p*a) = a+p*b := by
  linear_combination a*hp

theorem matchedSubtraction (f g p q : ℝ) :
    f-g = ((f-p)-(g-q))+(p-q) := by ring

theorem splitIntegral (lo lt hi ht poly polyt plo plot : ℝ) :
    (lo+hi)-(lt+ht) = (lo-lt)-(plo-plot)+
      ((hi-(poly-plo))-(ht-(polyt-plot)))+(poly-polyt) := by ring

theorem splitBound (lo lt hi ht p q a b L D R T : ℝ)
    (h₁ : lo-lt ≥ -L) (h₂ : a-b ≤ D)
    (h₃ : (hi-(p-a))-(ht-(q-b)) ≥ -R)
    (h₄ : p-q ≥ -T) :
    lo+hi-(lt+ht) ≥ -(L+D+R+T) := by linarith

theorem oneLongSlot (a b c d s : ℝ) (h : s ≤ a+b+c+d) :
    s/4 ≤ a ∨ s/4 ≤ b ∨ s/4 ≤ c ∨ s/4 ≤ d := by
  by_cases h₁ : s/4 ≤ a
  · exact Or.inl h₁
  by_cases h₂ : s/4 ≤ b
  · exact Or.inr (Or.inl h₂)
  by_cases h₃ : s/4 ≤ c
  · exact Or.inr (Or.inr (Or.inl h₃))
  exact Or.inr (Or.inr (Or.inr (by linarith)))

theorem productTest (u v x y d e : ℝ) (hv : |v| ≤ 1) (hx : |x| ≤ 1)
    (hu : |u-x| ≤ d) (hy : |v-y| ≤ e) :
    |u*v-x*y| ≤ d+e := by
  rw [show u*v-x*y=(u-x)*v+x*(v-y) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hv).trans hu)
    ((mul_le_of_le_one_left (abs_nonneg _) hx).trans hy)

#print axioms oddPrimitive
#print axioms discreteParts
#print axioms parityFold
#print axioms matchedSubtraction
#print axioms splitIntegral
#print axioms splitBound
#print axioms oneLongSlot
#print axioms productTest

end Filter102.Subtract102
end
