import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter80.Ratio
set_option maxHeartbeats 950000

theorem localLower {e z l : ℝ} (hp : 0 ≤ l) (hu : l ≤ 1) :
    (1/2-l^2/8)*e^2 ≤ (e^2+z^2)/2-l^2*(e^2+z^2)/12-
      5*l*|e*z|/24-l*z^2/48 := by
  have v : l^2*z^2 ≤ z^2 := by nlinarith [mul_le_mul_of_nonneg_right (show l^2 ≤ 1 by nlinarith) (sq_nonneg z)]
  rw [abs_mul]
  nlinarith [sq_nonneg (2*l*|e|-5*|z|),sq_abs z,
    congrArg (fun x : ℝ => l^2*x) (sq_abs e),mul_le_mul_of_nonneg_right hu (sq_nonneg z)]

theorem localUpper (l b z : ℝ) :
    (1/2+l^2/12)*b^2 +187*l*|b*z|/360+7573*z^2/10800 ≤
    (1/2+3*l^2/20)*b^2 + 2*z^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (48*l*|b|-187*|z|),sq_abs z,sq_nonneg z,
    congrArg (fun x : ℝ => l^2*x) (sq_abs b)]

theorem transfer {x L : ℝ} (h : 0 ≤ x) (hh : x ≤ L) :
    x*(L-x)/2 ≤ L^2/8 ∧ 0 ≤ x*(L-x) := by
  constructor
  · nlinarith [sq_nonneg (2*x-L)]
  · exact mul_nonneg h (sub_nonneg.mpr hh)

theorem comparison {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) :
    (1/4+3*x/40)*(2+x/8) ≤ (1+17*x/20)*(1/2-x/8) := by nlinarith

theorem meshCost {x v d : ℝ} (hx : 0 ≤ x)
    (hd : 0 ≤ d) (hh : 0 ≤ v) :
    (1+17*x/20)*(1+d)*v ≥ v := by
  have h1 : 0 ≤ x*(d*v) := by positivity
  nlinarith [mul_nonneg hx hh,mul_nonneg hd hh]

#print axioms localLower
#print axioms localUpper
#print axioms transfer
#print axioms comparison
#print axioms meshCost
end Filter80.Ratio
end
