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
namespace Filter101.Forcing101
set_option maxHeartbeats 2000000

theorem directTerm (m p u z r b : ℝ) (hm : 0 ≤ m)
    (hp : p ≤ u*z+r) (hz : u*z ≤ (m+1)*b) :
    p/(m+1) ≤ b+r/(m+1) := by
  have : 0 < m+1 := by linarith
  field_simp
  linarith

theorem spike (m : ℝ) (hm : 3 ≤ m) : 2/m^2 < 1/(m+1) := by
  have : 0 < m := by linarith
  field_simp
  nlinarith

theorem directBound (m A e U w : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ A)
    (he : 0 ≤ e) (hu : 0 ≤ U) (hw : w ≤ m*U) :
    A*e*m*(w+e)/(m+1) ≤ A*e*m*U+A*e^2 := by
  rw [div_le_iff₀ (show 0 < m+1 by linarith)]
  have h := mul_le_mul_of_nonneg_left hw (show 0 ≤ A*e*m by positivity)
  linarith [show 0 ≤ A*e*m*U by positivity, show 0 ≤ A*e^2 by positivity]

theorem absorbCurrent (a x q : ℝ) (hx : 0 ≤ x) (hq : q ≤ 1/2)
    (h : x ≤ a+q*x) : x ≤ 2*a := by
  nlinarith

theorem varianceGain (m h v : ℝ) (hm : 1 ≤ m) (hh : h=m+1/2)
    (hv : v=(4/45)*(m-1)/h) : 3*(v+(1/3)^2) ≤ 3/5 := by
  have : 0 < h := by linarith
  rw [hv]
  field_simp
  linarith

theorem loss (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (u+v/2)/2 ≤ 1-(1-u)*Real.exp (-v) := by
  have h : Real.exp (-v) ≤ 1-v/2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos v)]
    have a := Real.add_one_le_exp v
    nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ 1-v/2 by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1-u by linarith)]

theorem cubicSlack (x y m : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 2/5 ≤ m) :
    (x+y)/10 ≤ m*(x+y/2)/2 := by nlinarith

theorem aggregate {ι : Type*} (s : Finset ι) (p y : ι → ℝ)
    (h : ∑ i ∈ s, p i*y i = 1/3) (h2 : ∑ i ∈ s, p i*y i^2 ≤ 1/5) :
    2/5 ≤ 3 * ∑ i ∈ s, p i*y i*(1-y i) := by
  have e : ∀ i, p i*y i*(1-y i) = p i*y i-p i*y i^2 := by intro i; ring
  simp_rw [e, sum_sub_distrib]
  linarith

#print axioms directTerm
#print axioms spike
#print axioms directBound
#print axioms absorbCurrent
#print axioms varianceGain
#print axioms loss
#print axioms cubicSlack
#print axioms aggregate

end Filter101.Forcing101
end
