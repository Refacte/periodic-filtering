import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace Periodic.PhaseCell
noncomputable section
set_option maxHeartbeats 1500000
variable {x y p q z d h k u v : ℝ}

/-- The biased equalizer in centered coordinates. -/
theorem center (hpq : p+q=1)
    (e : q*(p+x)^2 + p*(q-y)^2 = p*q-z) :
    2*p*q*(y-x) = z+q*x^2+p*y^2 := by
  linear_combination p*q*hpq - e

theorem factors (hpq : p+q=1)
    (e : 2*p*q*(y-x) = z+q*x^2+p*y^2) :
    z+x^2=(2*p*q-p*(x+y))*(y-x) ∧
    z+y^2=(2*p*q+q*(x+y))*(y-x) ∧
    z+x*y=(2*p*q+(q-p)*(x+y)/2-(y-x)/2)*(y-x) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -e - x^2*hpq
  · linear_combination -e - y^2*hpq
  · linear_combination -e - (x^2+y^2)/2*hpq

theorem cross (hp : 0<p) (hq : 0<q)
    (a : -p ≤ x) (b : x ≤ 0) (c : 0 ≤ y) (f : y ≤ q)
    (e : 2*p*q*(y-x) = z+q*x^2+p*y^2) :
    p*q*(y-x) ≤ z := by
  have l := mul_nonneg hq.le (mul_nonneg (neg_nonneg.mpr b) (show 0 ≤ x+p by linarith))
  have r := mul_nonneg hp.le (mul_nonneg c (sub_nonneg.mpr f))
  linarith

/-- Reciprocal identity for critical increments and the first variation barrier. -/
theorem reciprocal (a : 0<h) (b : 0<k) (e : h-k=h^2+k^2) :
    1/k-1/h=2+(h-k)^2/(h*k) := by
  field_simp
  nlinarith

theorem envelope (a : 0 ≤ u) (b : u ≤ h) (c : h ≤ 1/2)
    (f : 0 ≤ k) (e : h-k=h^2+k^2)
    (g : 0 ≤ d) (j : d ≤ h-k)
    (t : (1+2*k)*v=(1-2*h)*u+d) : 0 ≤ v ∧ v ≤ k := by
  have m : 0 ≤ 1-2*h := by linarith
  have w : 0 < 1+2*k := by linarith
  constructor
  · apply nonneg_of_mul_nonneg_right _ w
    rw [t]
    exact add_nonneg (mul_nonneg m a) g
  · apply le_of_mul_le_mul_left _ w
    nlinarith [mul_le_mul_of_nonneg_left b m]

theorem strictBracket (a : 0 < x) (b : x < 1/3) (c : y ≤ 1/3+2*x) :
    0 < ((1-x)⁻¹^2-1)*(2/(3*(1-x))-y) := by
  have f : 0 < 1-x := by linarith
  apply mul_pos
  · rw [inv_pow,← one_div, sub_pos, lt_div_iff₀ (pow_pos f 2)]
    nlinarith
  · rw [sub_pos,lt_div_iff₀ (by positivity : 0 < 3*(1-x))]
    have j := mul_pos (show 0 < 1-2*x by linarith) (show 0 < 1-3*x by linarith)
    nlinarith [mul_le_mul_of_nonneg_right c (show 0 ≤ 3*(1-x) by positivity)]

#print axioms center
#print axioms factors
#print axioms cross
#print axioms reciprocal
#print axioms envelope
#print axioms strictBracket
end
end Periodic.PhaseCell
