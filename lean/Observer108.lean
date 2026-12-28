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
namespace Filter108.Observer108
set_option maxHeartbeats 2000000

theorem mixed (α c : ℝ) (hc : c ≠ 0) (h : α*(1+c^2)=2*c) :
    1-α^2*(1/c^2-1)+(α/c-1+α*c)*(α/c-1+α*(c-2*α))
    = α^2*(c^2-1/c^2)/2 := by
  have hu : α/c-1+α*c = 1 := by
    field_simp
    linear_combination h
  rw [hu]
  have hv : α/c-1+α*(c-2*α) = 1-2*α^2 := by linarith
  rw [hv]
  field_simp
  linear_combination -(α*(1+c^2)+2*c) * h

theorem mixedSign (α c : ℝ) (ha : 0 < α) (hc : 0 < c) (hu : c < 1) :
    α^2*(c^2-1/c^2)/2 < 0 := by
  have h : c^2 < 1 := by nlinarith
  have h' : 1 < 1/c^2 := by rw [lt_div_iff₀ (by positivity : 0 < c^2)]; linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
    (sub_neg.mpr (h.trans h'))) (by norm_num)

theorem orientation (u v p q : ℝ) (hu : 0 < u) (hv : 0 < v) (hp : p < 0)
    (hq : 0 < q) : 0 < u*q-v*p := by
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg hv hp).trans (mul_pos hu hq))

theorem fastTilt (r N d : ℝ) (hr : 0 < r) :
    r*(r*N/(1+r)*d)-r*N*d=r*N/(1+r)*(-d) := by
  field_simp
  ring

theorem removeTime (a b c d u v t : ℝ) :
    a*(u+c*t)+b*(v+d*t)-(a*c+b*d)*t = a*u+b*v := by ring

theorem independent (a b c d u v x y : ℝ) (hne : a*d-b*c ≠ 0)
    (h₁ : a*u+b*v=a*x+b*y) (h₂ : c*u+d*v=c*x+d*y) :
    u=x ∧ v=y := by
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a*d-b*c)*(u-x)=0 by
      linear_combination d*h₁-b*h₂)).resolve_left hne
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a*d-b*c)*(v-y)=0 by
      linear_combination a*h₂-c*h₁)).resolve_left hne

theorem geometric (q a c m : ℝ) (hq : q < 1)
    (h : a ≤ q*m+c) (hm : c/(1-q) ≤ m) : a ≤ m := by
  rw [div_le_iff₀ (by linarith : 0 < 1-q)] at hm
  linarith
#print axioms mixed
#print axioms mixedSign
#print axioms orientation
#print axioms fastTilt
#print axioms removeTime
#print axioms independent
#print axioms geometric

end Filter108.Observer108
end
