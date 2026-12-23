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
namespace Filter88.Lag88
set_option maxHeartbeats 1200000

theorem sixSite (v c a b x y z w : ℝ)
    (h : v*(a-b) = x-y) (k : v*(x-y) = z-w) :
    v*a - v*b + (c*v-1)*x + (1-c*v)*y - c*z + c*w = 0 := by
  linear_combination h + c*k

theorem difference (v d a b x y : ℝ) (h : x=v*a+d) (i : y=v*b+d) :
    v*(a-b) = x-y := by rw [h,i]; ring

theorem fourEstimate (r t v a b c d : ℝ) (hr : 0 < r) (ht : 0 < t) :
    (v*(a-b)-(c-d))^2*t ≤
    (a^2+r*b^2+t*c^2+t*r*d^2)*((1+1/r)*(1+v^2*t)) := by
  have h1 : r*(a-b)^2 ≤ (1+r)*(a^2+r*b^2) := by nlinarith [sq_nonneg (a+r*b)]
  have h2 : r*(c-d)^2 ≤ (1+r)*(c^2+r*d^2) := by nlinarith [sq_nonneg (c+r*d)]
  have h3 : (v*(a-b)-(c-d))^2*t ≤
      ((a-b)^2+t*(c-d)^2)*(1+v^2*t) := by
    nlinarith only [sq_nonneg ((a-b)+v*t*(c-d))]
  apply le_trans h3
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  field_simp
  linarith only [h1, mul_le_mul_of_nonneg_left h2 ht.le]

theorem denominator {r : ℝ} (lo : 49/100 ≤ r) (hi : r ≤ 1) :
    (1+1/r)*(1+(100001/100000 : ℝ)^2*r^3) ≤ 40001/10000 := by
  have hr : 0 < r := by linarith
  have h : 0 ≤ (1-r)*(r^3+2*r^2+2*r-1) := by
    apply mul_nonneg (by linarith)
    nlinarith [show 0 ≤ r^3 by positivity]
  have he : r^4 ≤ 1 := by exact pow_le_one₀ hr.le hi
  have he' : r^3 ≤ 1 := by exact pow_le_one₀ hr.le hi
  field_simp
  linarith

theorem contrast {v t e : ℝ} (hv : 99999/100000 ≤ v)
    (ht : 32/100 ≤ t) (he : e ≤ (47/100 : ℝ)^3*(1+47/100)) :
    (116/100 : ℝ) ≤ v*(1+t)-e := by nlinarith

theorem longPrice {p E g t : ℝ} (hg : 116/100 ≤ g)
    (ht : 0 < t) (hp : t*g^2 ≤ (40001/10000)*p)
    (he : 994/1000*(32/100)*p ≤ E) :
    99/1000*t ≤ E := by
  have hq : (116/100 : ℝ)^2 ≤ g^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hq ht.le, hp, he, ht]

theorem geometricFrom {x y c d : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hc : 0 ≤ c) (n : ℕ) (base : c*x^n < d*y^n) (hy : 0 < y)
    (m : ℕ) (hm : n ≤ m) : c*x^m < d*y^m := by
  induction m, hm using Nat.le_induction with
  | base => exact base
  | succ j _ ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxy (by positivity))
      (mul_lt_mul_of_pos_right ih hy)
#print axioms sixSite
#print axioms difference
#print axioms fourEstimate
#print axioms denominator
#print axioms contrast
#print axioms longPrice
#print axioms geometricFrom

end Filter88.Lag88
end
