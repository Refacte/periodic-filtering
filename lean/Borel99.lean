import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Filter99.Borel99
set_option maxHeartbeats 1600000

theorem generator (p r f g : ℝ) (hp : 0 < p) (h : f=p*g) :
    f/p + r*f = (1+r*p)*g := by
  rw [h]
  field_simp

theorem displacement (z y k : ℝ) (hy : y ≠ 0)
    (he : 1/y+k=1+z) : 1=y*(1+z-k) := by
  have : 1+z-k=1/y := by linarith
  rw [this]
  field_simp

theorem errorBall (r e q : ℝ) (hr : 0 < r) (he : e ≤ r/20) (hq : q ≤ 9/10) :
    e+q*r < r := by nlinarith

theorem derivativeGap (d x y z : ℝ)
    (h1 : x < 86/100) (h2 : y < 1/100) (h3 : z < 1/100)
    (hh : d ≤ x+y+z) : d < 9/10 := by linarith

theorem cauchyFactor (q x y : ℝ) (hx : 104 ≤ x) (hq : 0 ≤ q)
    (hy : y*x ≤ 32*q) (hp : 0 ≤ y) : y ≤ q/3 := by nlinarith

theorem triangleExponent (c k d : ℝ) (h : c=d-k) :
    (d+k)*(d+k-1)/2 + c*(c-1)/2 - d*(d-1)=k^2 := by
  rw [h]
  ring

theorem retainedThreshold (a b d k : ℝ)
    (h : 2*d ≤ k^2) (ha : 0 ≤ a) (hb : b ≤ a*(2*d-k^2)) : b ≤ 0 := by
  nlinarith
#print axioms generator
#print axioms displacement
#print axioms errorBall
#print axioms derivativeGap
#print axioms cauchyFactor
#print axioms triangleExponent
#print axioms retainedThreshold

end Filter99.Borel99
end
