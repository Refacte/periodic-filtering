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
namespace Filter104.Terminal104
set_option maxHeartbeats 2000000

theorem powerGain (x : ℝ) (h : 0 ≤ x) (p : ℕ) :
    1 + (p:ℝ)*x ≤ (1+x)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih h,
      show 0 ≤ (p:ℝ)*x^2 by positivity]

theorem normalized (x : ℝ) (hx : 100 ≤ x) (p : ℕ) :
    ((p:ℝ)+6-6)/(1+((p:ℝ)+6-6)/x) ≤
    x*(1-(1+6/x)/(1+1/x)^(p+6)) := by
  have h : 0 < x := by linarith
  have u : 1+6/x ≤ (1+1/x)^6 := by
    convert powerGain (1/x) (by positivity : 0 ≤ 1/x) 6 using 1
    norm_num
    ring
  rw [pow_add]
  have v : (1+6/x)/( (1+1/x)^p*(1+1/x)^6) ≤ 1/(1+(p:ℝ)*(1/x)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [one_mul,mul_comm (1+6/x)]
    exact mul_le_mul (powerGain _ (by positivity) p) u (by positivity) (by positivity)
  simp only [add_sub_cancel_right]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left v 1) h.le)
  exact le_of_eq (by field_simp; ring)

theorem valueGap (x : ℝ) (h : 100 ≤ x) :
    12 < x*(1-(1+6/x)/(1+1/x)^29) := by
  have u := normalized x h 23
  have hx : 0 < x := by linarith
  apply lt_of_lt_of_le _ u
  norm_num
  field_simp
  linarith

theorem derivativeGap (x : ℝ) (h : 100 ≤ x) :
    120/7 < x*(1-(1+6/x)/(1+1/x)^27) := by
  have u := normalized x h 21
  have hx : 0 < x := by linarith
  apply lt_of_lt_of_le _ u
  norm_num
  field_simp
  linarith

theorem supersolution (x g r f c : ℝ)
    (h : f ≤ c*x*(1-g*r)) :
    f+g*(r*(c*x)) ≤ c*x := by linarith

theorem derivativeBudget (x g r : ℝ) (gap : 120/7 < x*(1-g*r)) :
    4/(10:ℝ)^21 + g*(r*((7/(3*10^22))*x)) ≤ (7/(3*10^22))*x := by
  linarith

theorem terminalLimit (a b : ℝ) (h : ∀ e : ℝ, 0 < e → a ≤ b+e) :
    a ≤ b := by
  by_contra! h'
  linarith [h ((a-b)/2) (by linarith)]

theorem curvature (d t : ℝ) : t*d-d^2 ≤ t^2/4 := by
  nlinarith [sq_nonneg (t-2*d)]

#print axioms powerGain
#print axioms normalized
#print axioms valueGap
#print axioms derivativeGap
#print axioms supersolution
#print axioms derivativeBudget
#print axioms terminalLimit
#print axioms curvature

end Filter104.Terminal104
end
