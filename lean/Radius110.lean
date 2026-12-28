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
namespace Filter110.Radius110
set_option maxHeartbeats 2000000

theorem rectangleSupport (x y a b γ q : ℝ) (hx : |x| ≤ q) (hy : |y| ≤ γ*q) :
    |x*b+y*a| ≤ q*(|b|+γ*|a|) := by
  calc
    _ ≤ |x*b|+|y*a| := abs_add_le _ _
    _ = |x| * |b|+|y| * |a| := by rw [abs_mul,abs_mul]
    _ ≤ q*|b|+(γ*q)*|a| := add_le_add
      (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
    _ = _ := by ring

theorem collisionExclusion (p q m d t : ℝ)  
    (h : q*m < p*t) (h1 : |d| ≤ q*m) (h2 : p*t ≤ |d|) : False := by linarith

theorem exactRadius (R p : ℝ) (hp : 0 < p) (hr : R ≤ 2*p^2)
    (lower : ∀ d : ℝ, 0 < d → d < p → (p-d)*(2*p-d)/(1+2*d) ≤ R) :
    R = 2*p^2 := by
  by_contra hn
  have h : 0 < 2*p^2-R := sub_pos.mpr (lt_of_le_of_ne hr hn)
  let u := 3*p+2*|R|+1
  have hu : 0 < u := by dsimp [u]; positivity
  let d := min (p/2) ((2*p^2-R)/(2*u))
  have hd : 0 < d := by dsimp [d]; positivity
  have hl : d < p := (min_le_left _ _).trans_lt (by linarith)
  have hh : d*(2*u) ≤ 2*p^2-R := (le_div_iff₀ (by positivity : 0 < 2*u)).mp
    (min_le_right _ _)
  have hw := (div_le_iff₀ (by linarith : 0 < 1+2*d)).mp (lower d hd hl)
  have hk : 3*p+2*R ≤ u := by dsimp [u]; linarith [le_abs_self R]
  nlinarith [mul_le_mul_of_nonneg_left hk hd.le,mul_pos hd hu,sq_nonneg d]

theorem boundaryReal (x y A : ℝ) (ha : 0 < A) (h : x^2+y^2 = A^2)
    (hk : A ≤ |x|) : y=0 := by
  have hs : A^2 ≤ |x|^2 := by nlinarith
  rw [sq_abs] at hs
  nlinarith [sq_nonneg y]

#print axioms rectangleSupport
#print axioms collisionExclusion
#print axioms exactRadius
#print axioms boundaryReal

end Filter110.Radius110
end
