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
namespace Filter87.Faces87
set_option maxHeartbeats 1200000

theorem affineStrict {a b l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (h0 : a+b*l < 0) (h1 : a+b*u < 0) : a+b*x < 0 := by
  rcases le_total 0 b with hb | hb
  · linarith [mul_le_mul_of_nonneg_left hu hb]
  · linarith [mul_le_mul_of_nonpos_left hl hb]

theorem weightStrict {a b l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (h0 : (1-l)*a+l*b < 0) (h1 : (1-u)*a+u*b < 0) :
    (1-x)*a+x*b < 0 := by
  have he : ∀ t : ℝ, (1-t)*a+t*b = a+(b-a)*t := by intro t; ring
  rw [he] at h0 h1 ⊢
  exact affineStrict hl hu h0 h1

theorem exception {a b p q v w l c u : ℝ}
    (hc : 0 ≤ c) (hl : l ≤ c) (hu : c ≤ u)
    (h0 : a-2*((p+l*q)/(1+l))*b+(v+l*w)/(1+l) < -(1/20))
    (h1 : a-2*((p+u*q)/(1+u))*b+(v+u*w)/(1+u) < -(1/20))
    (hn : 0 ≤ l) :
    a-2*((p+c*q)/(1+c))*b+(v+c*w)/(1+c) < -(1/20) := by
  have aux : ∀ x : ℝ, 0 ≤ x →
      (a-2*((p+x*q)/(1+x))*b+(v+x*w)/(1+x) < -(1/20) ↔
       (a-2*p*b+v+1/20)+(a-2*q*b+w+1/20)*x < 0) := by
    intro x hx
    have hd : 0 < 1+x := by positivity
    field_simp
    constructor <;> intro h <;> linarith
  exact (aux c hc).mpr (affineStrict hl hu ((aux l hn).mp h0)
    ((aux u (hc.trans hu)).mp h1))

theorem leftHat (l u : ℝ) :
    (u-l)*(2-u-l) = (1-l)^2-(1-u)^2 := by ring

theorem rightHat (l u : ℝ) : (u-l)*(u+l) = u^2-l^2 := by ring

theorem innerContainment {l a b u : ℝ} (hl : 0 ≤ l)
    (hla : l ≤ a) (hab : a ≤ b) (hbu : b ≤ u) (hu : u ≤ 1) :
    (b-a)*(2-b-a) ≤ (u-l)*(2-u-l) ∧ (b-a)*(b+a) ≤ (u-l)*(u+l) := by
  rw [leftHat, leftHat, rightHat, rightHat]
  have h1 := mul_nonneg (sub_nonneg.mpr hla) (show 0 ≤ 2-l-a by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr hbu) (show 0 ≤ 2-u-b by linarith)
  constructor
  · linarith
  · nlinarith

theorem densitySpacing (c r x : ℝ) :
    (r*(x+2)-c)-(r*x-c) = 2*r := by ring
#print axioms affineStrict
#print axioms weightStrict
#print axioms exception
#print axioms leftHat
#print axioms rightHat
#print axioms innerContainment
#print axioms densitySpacing

end Filter87.Faces87
end
