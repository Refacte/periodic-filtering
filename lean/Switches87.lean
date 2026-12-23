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
namespace Filter87.Switches87
set_option maxHeartbeats 1200000

theorem hat (d e : ℝ) (h : e^2 + (1-d)^2 = 1) :
    e^2 = d*(2-d) := by linarith

theorem backwardSquare {d e : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1)
    (h : e^2 = d*(2-d)) : d ≤ e^2 := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hu)]

theorem productStep {d e r : ℝ} (hd : 0 < d) (hu : d < 1) (hr : 0 < r)
    (h : e^2 = d*(2-d)) :
    (2/r)*(d^2/e^2)*((1-d/2)/(1-d)) = d/(r*(1-d)) := by
  have h1 : 0 < 1-d := by linarith
  have h2 : 0 < 2-d := by linarith
  rw [h]
  field_simp

theorem combine {x y z : ℝ} (hy : 0 < y) (hz : 0 < z) (a b p q : ℝ) :
    a*(x^2/y^2)*p*(b*(y^2/z^2)*q) = a*b*(x^2/z^2)*(p*q) := by
  field_simp

theorem productRun {r : ℝ} (hr : 0 < r) (d : ℕ → ℝ)
    (hp : ∀ i, 0 < d i) (hb : ∀ i, d i < 1)
    (h : ∀ i, d (i+1)^2 = d i*(2-d i)) (n : ℕ) :
    (∏ i ∈ Finset.range n, d i/(r*(1-d i))) =
    (2/r)^n * (d 0^2/d n^2) * ∏ i ∈ Finset.range n, (1-d i/2)/(1-d i) := by
  induction n with
  | zero =>
    simp [ne_of_gt (hp 0)]
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih,
        ← productStep (hp n) (hb n) hr (h n), pow_succ]
    exact combine (hp n) (hp (n+1)) _ _ _ _

theorem scaledStep {d e r P W H : ℝ} (hu : d < 1) (hr : 0 < r)
    (h : e^2 = d*(2-d)) (hw : W=d/(r*(1-d))*(H-P)) :
    d^2*P = d^2*H-r*(1-d)/(2-d)*(e^2*W) := by
  have h1 : 0 < 1-d := by linarith
  have h2 : 0 < 2-d := by linarith
  rw [hw,h]
  field_simp
  ring

theorem halfCoefficient {r d : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hd : 0 ≤ d) (h1 : d ≤ 1) :
    0 ≤ r*(1-d)/(2-d) ∧ r*(1-d)/(2-d) ≤ 1/2 := by
  have h2 : 0 < 2-d := by linarith
  constructor
  · exact div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr h1)) h2.le
  · apply (div_le_iff₀ h2).mpr
    nlinarith

theorem exitBound {c H V : ℝ} (h : |H| ≤ 2) (hc : 0 ≤ c) (hc1 : c ≤ 1/2)
    (hv : |V| ≤ 4) : |H-c*V| ≤ 4 := by
  apply le_trans (abs_sub _ _)
  rw [abs_mul, abs_of_nonneg hc]
  nlinarith [mul_le_mul_of_nonneg_left hv hc]
#print axioms hat
#print axioms backwardSquare
#print axioms productStep
#print axioms combine
#print axioms productRun
#print axioms scaledStep
#print axioms halfCoefficient
#print axioms exitBound

end Filter87.Switches87
end
