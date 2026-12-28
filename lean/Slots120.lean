import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

namespace Filter120.Slots
variable {R : Type*} [CommRing R]

theorem vanishing (e a b : R) (h : e^230 = 0) :
    (e^115*a)*(e^115*b) = 0 := by
  calc
    _ = e^230*(a*b) := by ring
    _ = 0 := by rw [h,zero_mul]

theorem action (e a b p q z : R) (h : e^230 = 0) :
    (p+q*e+z*e^2)*(a*e^228+b*e^229) =
      (p*a)*e^228+(p*b+q*a)*e^229 := by
  calc
    _ = (p*a)*e^228+(p*b+q*a)*e^229 + e^230*(q*b+z*a+z*b*e) := by ring
    _ = _ := by rw [h,zero_mul,add_zero]

theorem reweight (A B x y t : ℝ) (hx : x ≤ A) (hy : x+y ≤ B)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    x+t*y ≤ (1-t)*A+t*B := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hx),
    mul_nonneg ht (sub_nonneg.mpr hy)]

#print axioms vanishing
#print axioms action
#print axioms reweight
end Filter120.Slots
