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
namespace Filter84.Caps84
set_option maxHeartbeats 1200000

/-- Integrate twice the affine upper envelope up to any cut before its zero. -/
theorem truncated (v t s : ℝ) (hs : 0 < s) :
    2*v*t-s*t^2 ≤ v^2/s := by
  apply (le_div_iff₀ hs).2
  nlinarith [sq_nonneg (v-s*t)]

theorem secant (v w y : ℝ) (hv : 0 < v) (hw : 0 < w) (hy : y < 0) :
    0 < (v-y)/w ∧ v^2/((v-y)/w)=v^2*w/(v-y) := by
  have h : 0 < v-y := by linarith
  constructor
  · exact div_pos h hw
  · field_simp

theorem capEnvelope {v t k s : ℝ} (hk : k ≤ v-s*t) :
    2*max 0 k ≤ 2*max 0 (v-s*t) :=
  mul_le_mul_of_nonneg_left (max_le_max_left 0 hk) (by norm_num)

theorem defect (x y : ℝ) {u : ℝ} (hu : |u| ≤ 1) :
    |x|-u*x ≤ |y|-u*y+2*|x-y| := by
  have h := abs_add_le (x-y) y
  rw [sub_add_cancel] at h
  have k : |u*(x-y)| ≤ |x-y| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hu
  linarith [neg_le_abs (u*(x-y))]

theorem modeMismatch (x y : ℝ) (hx : x < 1) (hy : y < 1) :
    |1/(1-x)-1/(1-y)|=|x-y|/((1-x)*(1-y)) := by
  have a := sub_pos.mpr hx
  have b := sub_pos.mpr hy
  have h : 1/(1-x)-1/(1-y)=(x-y)/((1-x)*(1-y)) := by
    field_simp
    ring
  rw [h, abs_div, abs_of_pos (mul_pos a b)]

theorem switchPair (v w m a : ℝ) (hm : 2*m=1+v-w)
    (ha : 4*m*a=2*m-v-w-2*m^2) :
    v+1-2*m=w ∧ v+1/2-(1-a)^2+(1-(a+m))^2=0 := by
  constructor
  · linarith
  · nlinarith

theorem scale {x r : ℝ} (hr : r < 1) (hl : 1-x ≤ r) :
    1-x ≤ x*r/(1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr)).2
  nlinarith

theorem riskBound {H R U l : ℝ} (hl : l < 1) (hu : 0 ≤ U)
    (h : H-R ≤ U) (hr : 1-l ≤ 32*R) :
    H/R-1 ≤ 32*U/(1-l) := by
  have hp : 0 < R := by linarith
  rw [div_sub_one hp.ne']
  apply (div_le_div_iff₀ hp (sub_pos.mpr hl)).2
  nlinarith [mul_le_mul_of_nonneg_right h (sub_pos.mpr hl).le,
    mul_le_mul_of_nonneg_left hr hu]

#print axioms truncated
#print axioms secant
#print axioms capEnvelope
#print axioms defect
#print axioms modeMismatch
#print axioms switchPair
#print axioms scale
#print axioms riskBound

end Filter84.Caps84
end
