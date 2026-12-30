import DividedPrimitive
import DividedSolve
namespace Periodic.DividedCancellation
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedWeights Periodic.DividedSolve
open Periodic.DividedPrimitive Periodic.DividedSize

theorem extend {m t : ℕ} (ht : m ≤ t) (A : Index → ℝ) (x v : ℝ) :
    value m (Q m A) x v = value t (Q m A) x v := by
  apply sum_subset
  · intro b hb
    exact inside.mpr (lt_of_lt_of_le (inside.mp hb) ht)
  intro b _ hb
  rw [(equation m A b).trans (if_neg (fun e => hb (inside.mpr e))), zero_mul]

theorem difference (t : ℕ) (f g : Index → ℝ) (x v : ℝ) :
    value t (fun b => f b - g b) x v = value t f x v - value t g x v := by
  simp only [value,sub_mul,sum_sub_distrib]

theorem identity {m t : ℕ} (ht : 2*m ≤ t) (A : Index → ℝ) (x v : ℝ) :
    (x^2+v)/2 * value t A x v - P m (Q m A) (x+(x^2+v)/2) v + P m (Q m A) x v =
    (x^2+v)/2 * value t (D m A) x v := by
  rw [show ∀ a b c : ℝ, a-b+c = a-(b-c) by intros; ring, primitive ht, extend (m:=m) (t:=t) (by omega) A]
  unfold D
  rw [difference, difference]
  unfold T
  ring

theorem integrated {m t : ℕ} {r : ℝ} (hr : 0 ≤ r) (hm : m*r ≤ (1:ℝ)) (ht : 2*m ≤ t)
    (A : Index → ℝ) (ha : size (box t) (rad r) A ≤ 43) :
    ∑ a ∈ box m, |Q m A a / (a.1+1:ℝ)| * r^(wt a+1) ≤ 172 * r := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (solve hr hm ht A ha).1 hr)
  rw [size,sum_mul]
  apply sum_le_sum
  intro a _
  rw [abs_div,abs_of_pos (show (0:ℝ)<a.1+1 by positivity),pow_succ, ←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr
  exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) (by simp)) (pow_nonneg hr _)

#print axioms extend
#print axioms difference
#print axioms identity
#print axioms integrated
end
end Periodic.DividedCancellation
