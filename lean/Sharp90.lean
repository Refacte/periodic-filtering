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
namespace Filter90.Sharp90
set_option maxHeartbeats 1200000

/- The excess is scaled by the signed difference of two optimal heights.
The identities below retain this small difference even for an even stride. -/
theorem affineError (a x y X Y δ e f v : ℝ)
    (hx : X = x + δ*e) (hy : Y = y + δ*f) (hv : a-Y = v*(a-X)) :
    δ*f = v*(δ*e)+(x-y)+(1-v)*(a-x) := by
  rw [hx, hy] at hv
  linarith

theorem increment (e f E F d a : ℝ) (he : E = e+a+d) (hf : F = f-a+d) :
    E+F = (e+f)+2*d := by rw [he,hf]; ring

theorem meanShift (t m d : ℝ) (ht : t < 1) :
    d + (2*d*t/(1-t))*((1-m)/2) = (1-t*m)/(1-t)*d := by
  have h : 1-t ≠ 0 := by linarith
  field_simp
  ring

theorem paritySquare (m t : ℝ) (hm : m^2 = 1) :
    (1-t)^2 + t*(1-m)^2 = (1-t*m)^2 := by
  linear_combination (t-t^2)*hm

theorem centerSquare (m u w t : ℝ) (hm : m^2 = 1) :
    (1-t*m)^2*((1-t)^2*u^2 + t*((1-m)*u+w)^2) =
    ((1-t*m)^2*u+t*(1-m)*w)^2 + t*(1-t)^2*w^2 := by
  have hp := paritySquare m t hm
  rw [← hp]
  ring

theorem centerMinimum (m w t : ℝ) (hm : m^2 = 1) (hh : 0 < 1-t*m) :
    ∃ u : ℝ, ∀ v : ℝ,
      (1-t*m)^2*((1-t)^2*u^2 + t*((1-m)*u+w)^2) = t*(1-t)^2*w^2 ∧
      t*(1-t)^2*w^2 ≤ (1-t*m)^2*((1-t)^2*v^2 + t*((1-m)*v+w)^2) := by
  refine ⟨-(t*(1-m)*w)/(1-t*m)^2, fun v => ?_⟩
  rw [centerSquare _ _ _ _ hm, centerSquare _ v _ _ hm]
  have h := ne_of_gt (sq_pos_of_pos hh)
  rw [mul_div_cancel₀ _ h, neg_add_cancel, zero_pow (by decide : 2 ≠ 0), zero_add]
  exact ⟨rfl, le_add_of_nonneg_left (sq_nonneg _)⟩

theorem freeSquare (A D y : ℝ) :
    (A+D)*(A*(1+y)^2 + D*y^2) = A*D + (A+(A+D)*y)^2 := by ring

theorem freeMinimum (A D : ℝ) (ha : 0 < A) (hd : 0 < D) :
    ∃ y : ℝ, ∀ z : ℝ, (A+D)*(A*(1+y)^2 + D*y^2) = A*D ∧
    A*D ≤ (A+D)*(A*(1+z)^2 + D*z^2) := by
  refine ⟨-A/(A+D), fun z => ?_⟩
  rw [freeSquare, freeSquare _ _ z, mul_div_cancel₀ _ (ne_of_gt (add_pos ha hd)),
    add_neg_cancel, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact ⟨rfl, le_add_of_nonneg_right (sq_nonneg _)⟩

theorem factor (r : ℝ) (hr : 0 < r) (ht : r < 1) :
    (4*r/(1-r)) / ((1-r)+4*r/(1-r)) = 4*r/(1+r)^2 := by
  have h : 0 < 1-r := by linarith
  have h' : 0 < (1-r)+4*r/(1-r) := by positivity
  field_simp
  ring

theorem crossPrice (r : ℝ) (hr : 0 < r) (ht : r < 1) :
    (1/(1-r^2)^2)/(4/(1+r)^2*(4*r/(1+r)^2)) = (1+r)^2/(16*r*(1-r)^2) := by
  have h : 0 < 1-r := by linarith
  rw [show 1-r^2 = (1-r)*(1+r) by ring]
  field_simp
  ring

theorem evenOrder (x S : ℝ) (n : ℕ) (h : ↑n*x < S) :
    ((n:ℝ)+1)*S > (n:ℝ)*(S+x) := by linarith

theorem secantLower (h H d D : ℝ) (hh : 0 < h) (hH : 0 < H)
    (h1 : 0 < d) (h2 : D < 0) : 0 < H*d-h*D :=
  sub_pos.mpr ((mul_neg_of_pos_of_neg hh h2).trans (mul_pos hH h1))

theorem twoStepRatio (a b r c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : c = r*a/b * (r*b/a)) : c = r^2 := by
  rw [h]
  field_simp

#print axioms affineError
#print axioms increment
#print axioms meanShift
#print axioms paritySquare
#print axioms centerSquare
#print axioms centerMinimum
#print axioms freeSquare
#print axioms freeMinimum
#print axioms factor
#print axioms crossPrice
#print axioms evenOrder
#print axioms secantLower
#print axioms twoStepRatio

end Filter90.Sharp90
end
