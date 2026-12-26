import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter96.Isolation96
open Finset
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι]

theorem functionalBound (p y : ι → ℝ) (b : ℝ) (hy : ∀ i, |y i| ≤ b) :
    |∑ i, p i * y i| ≤ (∑ i, |p i|)*b := by
  rw [sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)

theorem rankIsolation (p y : ι → ℝ) (a m e L : ℝ) (he : 0 ≤ e)
    (hy : ∀ i, |y i| ≤ e) (hp : ∑ i, |p i| ≤ L)
    (ht : |(∑ i, p i * y i) - a| ≤ m/2) (hm : m ≤ |a|) :
    m/2 ≤ L*e := by
  have h := (functionalBound p y e hy).trans (mul_le_mul_of_nonneg_right hp he)
  have g := abs_sub (∑ i, p i*y i) ((∑ i, p i*y i)-a)
  rw [sub_sub_cancel] at g
  linarith

theorem weightedLower (a b c d : ℝ) (ha : a ≤ b) (hb : 0 ≤ b)
   (hc : c ≤ d) (hc0 : 0 ≤ c) : a*c ≤ b*d := mul_le_mul ha hc hc0 hb

theorem cutAbsorb (q x e : ℝ) (hq : |q| ≤ x/2) (h : |x-q| ≤ e) :
    x ≤ 2*e := by linarith [le_abs_self q, le_abs_self (x-q)]

theorem shiftLoss (m d : ℝ) :
    ((d+m)*(d+m-1)-d*(d-1))/2 = d*m+m*(m-1)/2 := by ring

theorem doubledExponent (B d : ℝ) :
    2*(B*d + 2*(d*(d-1)/2)) = 2*d*(B+d-1) := by ring

theorem prescribedSplit (N B : ℝ) :
    2*B*(N-B)+(N-B)*(N-B-1) = N*(N-1)-B*(B-1) := by ring

theorem optimalRatio (x : ℝ) (hp : 0 < x) :
    ((1-x)/x)^2 < 1 ↔ 1/2 < x := by
  rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hp)]
  constructor <;> intro h <;> nlinarith

#print axioms functionalBound
#print axioms rankIsolation
#print axioms weightedLower
#print axioms cutAbsorb
#print axioms shiftLoss
#print axioms doubledExponent
#print axioms prescribedSplit
#print axioms optimalRatio

end Filter96.Isolation96
end
