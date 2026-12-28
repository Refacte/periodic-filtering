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
namespace Filter110.Trees110
set_option maxHeartbeats 2000000

theorem scalarClosure (q e a B m : ℝ) (he : 0 ≤ e) (hq : 0 ≤ q)
    (ha : a ≤ m) (hb : 1/2 ≤ 1-B*a) (hc : 4*e ≤ (1-q)*m) :
    q*a + e/(1-B*a)^2 ≤ m := by
  have hp : 0 < 1-B*a := by linarith
  have hw : 1/4 ≤ (1-B*a)^2 := by nlinarith
  have hj : e/(1-B*a)^2 ≤ 4*e := by
    apply (div_le_iff₀ (by positivity : 0 < (1-B*a)^2)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hw he]
  nlinarith [mul_le_mul_of_nonneg_left ha hq]

theorem boundedTrees (u : ℕ → ℝ) (q e B m : ℝ) (he : 0 ≤ e) (hq : 0 ≤ q)
    (hb : 0 ≤ B) (hm : B*m ≤ 1/2) (hc : 4*e ≤ (1-q)*m)
    (h0 : u 0 ≤ m) (step : ∀ n, u (n+1) ≤ q*u n+e/(1-B*u n)^2) :
    ∀ n, u n ≤ m := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    apply (step n).trans
    apply scalarClosure q e (u n) B m he hq ih _ hc
    nlinarith [mul_le_mul_of_nonneg_left ih hb]

theorem edgeSplit (rate spent total : ℝ) :
    -rate*spent+ -rate*(total-spent) = -rate*total := by ring

theorem contact (dist η l c err : ℝ) (hl : 0 < l) (h : err < c*η)
    (lo : c*(η*l) ≤ dist) (hi : dist ≤ err*l) : False := by
  nlinarith [mul_lt_mul_of_pos_right h hl]

theorem pathDiameter (u v joint R η l : ℝ) (he : 0 ≤ η)
    (hu : u ≤ l) (hv : v ≤ l) (hj : u+v-2*joint ≤ l) :
    (R+η*u)+(u+v-2*joint)+(R+η*v) ≤ 2*R+(1+2*η)*l := by
  nlinarith [mul_le_mul_of_nonneg_left hu he,mul_le_mul_of_nonneg_left hv he]

theorem weightProduct (u : ℕ → ℝ) (n : ℕ) (k : ℝ) :
    ∑ i ∈ range n, k*u i = k * ∑ i ∈ range n, u i := by rw [mul_sum]

#print axioms scalarClosure
#print axioms boundedTrees
#print axioms edgeSplit
#print axioms contact
#print axioms pathDiameter
#print axioms weightProduct

end Filter110.Trees110
end
