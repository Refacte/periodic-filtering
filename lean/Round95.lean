import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter95.Round95
open Finset
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι]

theorem secondDiff (a b c u v : ℝ) :
    (a+u) - 2*(b+u+v) + (c+u+2*v) = a - 2*b + c := by ring

theorem finiteGain (a x : ι → ℝ) (b L : ℝ) (hb : 0 ≤ b)
    (hx : ∀ j, |x j| ≤ b) (ha : ∑ j, |a j| ≤ L) :
    |∑ j, a j * x j| ≤ L*b := by
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ (mul_le_mul_of_nonneg_right ha hb))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

theorem absorb (M δ E G : ℝ) (he : 0 ≤ E) (hs : M*δ ≤ 1/2)
    (hr : E ≤ M * (δ*G + δ*(M^2*G + E) + δ)) :
    E ≤ 2*M*δ*((1+M^2)*G+1) := by
  have hh := mul_le_mul_of_nonneg_right hs he
  nlinarith

theorem guarded (M δ E G : ℝ) (hm : 1 ≤ M) (hg : 1 ≤ G)
    (hs : M*δ ≤ 1/2) (he : E ≤ 2*M*δ*((1+M^2)*G+1)) :
    M^2*G + E ≤ 4*M^2*G := by
  have hm2 : 1 ≤ M^2 := by nlinarith
  have hw := mul_le_mul_of_nonneg_right hm2 (show 0 ≤ G by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ (1+M^2)*G+1 by nlinarith)]

theorem pairRadius (x a h : ℝ) (hx : h/2 ≤ |x|) :
    a+h/2 ≤ max |x-a| |x+a| := by
  rcases le_total 0 x with h1 | h1
  · rw [abs_of_nonneg h1] at hx
    exact le_trans (by linarith : a+h/2 ≤ x+a) ((le_abs_self _).trans (le_max_right _ _))
  · rw [abs_of_nonpos h1] at hx
    exact le_trans (by linarith : a+h/2 ≤ -(x-a)) ((neg_le_abs _).trans (le_max_left _ _))

theorem boundedSlope (m n u b h : ℝ) (hn : |m-n| ≤ h) (hu : |u| ≤ b) (hh : 0 ≤ h) :
    |m*u - n*u| ≤ h*b := by
  rw [← sub_mul, abs_mul]
  exact mul_le_mul hn hu (abs_nonneg _) hh

#print axioms secondDiff
#print axioms finiteGain
#print axioms absorb
#print axioms guarded
#print axioms pairRadius
#print axioms boundedSlope

end Filter95.Round95
end
