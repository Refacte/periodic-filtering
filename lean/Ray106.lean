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
namespace Filter106.Ray106
set_option maxHeartbeats 2000000

theorem wronskian (a b c d x y v w p q : ℝ) :
    (a*x+b*y)*(c*v+d*w+q) - (c*x+d*y)*(a*v+b*w+p) =
    (a*d-b*c)*(x*w-y*v)+(a*x+b*y)*q-(c*x+d*y)*p := by ring

theorem cocycle (d e c r : ℝ) (hc : c ≠ 0) (h : d*c = r*e) :
    d = r*e/c := (eq_div_iff hc).2 h

theorem transport (u e : ℕ → ℝ) (r : ℝ)
    (h : ∀ j, u j = r*u (j+1) + e j) (m : ℕ) :
    u 0 = r^m*u m + ∑ j ∈ range m, r^j*e j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ, ih, h m]
    ring

theorem rayBound (u e : ℕ → ℝ) (r b : ℝ)
    (h : ∀ j, u j = r*u (j+1)+e j) (hr : 0 ≤ r)
    (m : ℕ) (hu : |r^m*u m| ≤ b)
    (he : ∀ j < m, |r^j*e j| ≤ (1-r)*r^j*b) (hb : 0 ≤ b) :
    |u 0| ≤ 2*b := by
  have hsum : ∑ j ∈ range m, (1-r)*r^j*b = (1-r^m)*b := by
    clear hu he
    induction m with
    | zero => simp
    | succ j ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [transport u e r h m]
  apply le_trans (abs_add_le _ _)
  have he' := sum_le_sum (s:=range m) (fun i hi => he i (mem_range.mp hi))
  rw [hsum] at he'
  have hq := le_trans (abs_sum_le_sum_abs (fun j => r^j*e j) (range m)) he'
  nlinarith [mul_nonneg (pow_nonneg hr m) hb]

theorem phaseProjection (a b x y v w : ℝ) (h : 2*(a*x+b*y)=1) :
    v-2*x*(a*v+b*w) = -2*b*(x*w-y*v) ∧
    w-2*y*(a*v+b*w) =  2*a*(x*w-y*v) := by
  constructor
  · linear_combination -v*h
  · linear_combination -w*h

theorem nonescape (X Y U V B E C : ℝ)
    (hx : |X - U*B| ≤ E) (hy : |Y - V*B| ≤ E)
    (hu : |U| ≤ C) (hv : |V| ≤ C) :
    max |X| |Y| ≤ E+C*|B| := by
  apply max_le
  · calc
      |X| = |X-U*B+U*B| := by ring_nf
      _ ≤ |X-U*B|+|U*B| := abs_add_le _ _
      _ ≤ E+C*|B| := by rw [abs_mul]; exact add_le_add hx (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  · calc
      |Y| = |Y-V*B+V*B| := by ring_nf
      _ ≤ |Y-V*B|+|V*B| := abs_add_le _ _
      _ ≤ E+C*|B| := by rw [abs_mul]; exact add_le_add hy (mul_le_mul_of_nonneg_right hv (abs_nonneg _))

#print axioms wronskian
#print axioms cocycle
#print axioms transport
#print axioms rayBound
#print axioms phaseProjection
#print axioms nonescape

end Filter106.Ray106
end
