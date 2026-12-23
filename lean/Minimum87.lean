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
namespace Filter87.Minimum87
set_option maxHeartbeats 1200000

theorem eliminate (A B u : ℝ) :
    (A+B)*(A*(u-1)^2+B*u^2) = A*B + ((A+B)*u-A)^2 := by ring

theorem minCenter {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (u : ℝ) :
    A*B/(A+B) ≤ A*(u-1)^2+B*u^2 := by
  apply (div_le_iff₀ (add_pos ha hb)).mpr
  linarith [eliminate A B u, sq_nonneg ((A+B)*u-A)]

theorem attainsCenter {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    A*(A/(A+B)-1)^2+B*(A/(A+B))^2 = A*B/(A+B) := by
  have hh : 0 < A+B := by linarith
  field_simp
  ring

theorem offsetSquare (B C u a d : ℝ) :
    (C+B*a^2)*(B*(u+a*d)^2+C*d^2)
      = B*C*u^2 + ((C+B*a^2)*d+B*a*u)^2 := by ring

theorem freeMinimum {A B C : ℝ} (a : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (u d : ℝ) :
    let J := B*C/(C+B*a^2)
    A*J/(A+J) ≤ A*(u-1)^2+B*(u+a*d)^2+C*d^2 := by
  intro J
  have hj : 0 < J := by unfold J; positivity
  have e : J*u^2 ≤ B*(u+a*d)^2+C*d^2 := by
    unfold J
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < C+B*a^2)).mpr
    linarith [offsetSquare B C u a d, sq_nonneg ((C+B*a^2)*d+B*a*u)]
  linarith [minCenter hA hj u]

theorem freeAttains {A B C : ℝ} (a : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) :
    let J := B*C/(C+B*a^2)
    let u := A/(A+J)
    let d := -(B*a*u)/(C+B*a^2)
    A*(u-1)^2+B*(u+a*d)^2+C*d^2 = A*J/(A+J) := by
  intro J u d
  have hj : 0 < J := by unfold J; positivity
  have hv : 0 < C+B*a^2 := by positivity
  have e : J*u^2 = B*(u+a*d)^2+C*d^2 := by
    unfold J d
    field_simp
    ring
  rw [add_assoc, ← e]
  exact attainsCenter hA hj

theorem ratioFactor (x y : ℝ) :
    (1-x^2)*(1-y^2)+(x-y)^2 = (1-x*y)^2 := by ring

theorem priceIdentity (t m : ℝ) :
    (1-t)*(1-t*m^2)+t*(1-m)^2 = (1-t*m)^2 := by ring

theorem factorProduct {A D J F p k : ℝ} (hD : D ≠ 0) (hJ : J ≠ 0)
    (hF : F ≠ 0) (hk : 1+A/D=k) (hp : 1+A/F=p)
    (hj : 1/J=1/D+k/F) : 1+A/J=k*p := by
  rw [← hp]
  linear_combination (norm := (field_simp; ring)) A * hj + hk

theorem geometricVariance (t b x : ℝ) :
    (1-t)^2*b^2+2*t*(1-t)*b*x+t*(1+t)*x^2 =
    ((1-t)*b+t*x)^2+t*x^2 := by ring
#print axioms eliminate
#print axioms minCenter
#print axioms attainsCenter
#print axioms offsetSquare
#print axioms freeMinimum
#print axioms freeAttains
#print axioms ratioFactor
#print axioms priceIdentity
#print axioms factorProduct
#print axioms geometricVariance

end Filter87.Minimum87
end
