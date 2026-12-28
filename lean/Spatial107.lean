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
namespace Filter107.Spatial107
set_option maxHeartbeats 2000000

theorem firstDerivative (α c : ℝ) (hc : c ≠ 0)
    (h : α*(1+c^2)=2*c) : α*(c+1/c)-1=1 := by
  field_simp
  linear_combination h

theorem secondDerivative (α c s : ℝ) (hc : c ≠ 0) (hs : s*(1-c^2)=c^2) :
    α/s*(α/c-1)+(1/c-α/s)-c = (c-α)^2/(c*s) := by
  have h0 : s ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hs
    exact (pow_ne_zero 2 hc) hs.symm
  field_simp
  linear_combination hs

theorem transverse (u v c f : ℝ) (hu : u+v*c=0)
    (hn : u ≠ 0 ∨ v ≠ 0) (hf : 0 < f) : v*f ≠ 0 := by
  have hv : v ≠ 0 := by
    intro hv
    rcases hn with h|h
    · rw [hv,zero_mul,add_zero] at hu
      exact h hu
    · exact h hv
  exact mul_ne_zero hv hf.ne'

theorem oddCoefficient (x z : ℝ) (hx : 4 ≤ x) (hz : 1 ≤ z) :
    1/2 ≤ (1-2/x)*z := by
  have hxx : 0 < x := by linarith
  have h : 1/2 ≤ 1-2/x := by
    have hp : 2/x ≤ 1/2 := by rw [div_le_iff₀ hxx]; linarith
    linarith
  nlinarith

theorem halfDisk (x y r : ℝ) (h : x^2+y^2=r^2) :
    (r^2-x^2+y^2)^2+(2*x*y)^2 = 4*y^2*r^2 := by
  rw [← h]
  ring

theorem rescaleSaving (τ gap W T C : ℝ)
    (hw : 0 ≤ W) (h : C ≤ gap*T/4) :
    (τ-gap/2)*T*W + C*W ≤ (τ-gap/4)*T*W := by
  nlinarith [mul_le_mul_of_nonneg_right h hw]

theorem deficitMass (mean lower upper err pos neg : ℝ)
    (h1 : lower-err ≤ mean) (h2 : upper ≤ lower+err)
    (h3 : neg-pos ≤ upper-mean) (h4 : pos ≤ err) :
    neg ≤ 3*err := by linarith

theorem countDensity (P x : ℝ) (hp : P ≠ 0) :
    (1/(2*P^2))*(x+P^2-(x-P^2))=1 := by
  field_simp
  ring

#print axioms firstDerivative
#print axioms secondDerivative
#print axioms transverse
#print axioms oddCoefficient
#print axioms halfDisk
#print axioms rescaleSaving
#print axioms deficitMass
#print axioms countDensity

end Filter107.Spatial107
end
