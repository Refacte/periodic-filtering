import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Filter99.Drift99
set_option maxHeartbeats 1600000

theorem centerShift (m γ g d : ℝ) :
    γ*(-m/2+3/4*(2*m+1)*d)+g*m =
    (3*γ/2)*(m+1/2)*d+(g-γ/2)*m := by ring

theorem compatibility (γ d w dx q r : ℝ)
    (hg : γ*d*w = q-w*(dx-d)/2) (hr : r=3*γ/2) :
    2/3*d*w*r+w*(dx-d)/2=q := by
  rw [hr]
  linarith

theorem fifth (q d w dx r u : ℝ) (hw : 2*w*u^2=1)
    (hq : q=2/3*d*w*r+w*(dx-d)/2) :
    d*r*u/2+(dx-d)*3*u/8=3*u^3*q/2 := by
  rw [hq]
  have e := congrArg (fun z : ℝ => z*(d*r*u/2+(dx-d)*3*u/8)) hw
  dsimp at e
  linarith

theorem weightedVariance (V H c s : ℝ)
    (hc : 0 < c) (hv : V ≤ H^2+(H^2/c)*s) (hs : s ≤ 1-c) :
    V ≤ H^2/c := by
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ H^2/c by positivity)
  calc
    _ ≤ H^2+(H^2/c)*(1-c) := by linarith
    _ = _ := by field_simp; ring

theorem sizeMoment (i j k m : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hm : i+j+k=m-1) (u : ℝ)
    (h1 : i ≤ u) (h2 : j ≤ u) (h3 : k ≤ u) :
    i^2+j^2+k^2 ≤ u*(m-1) := by
  rw [← hm]
  nlinarith

#print axioms centerShift
#print axioms compatibility
#print axioms fifth
#print axioms weightedVariance
#print axioms sizeMoment

end Filter99.Drift99
end
