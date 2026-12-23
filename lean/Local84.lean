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
namespace Filter84.Local84
set_option maxHeartbeats 1200000

/-- The first cut changes the auxiliary height by the linear interpolant,
so that the jump in slope there is unchanged. -/
theorem patchJump (t a y : ℝ) (ht : 0 < t) (ha : t < a) :
    ((1-t/a)*y-y)/t=(0-(1-t/a)*y)/(a-t) := by
  have h := sub_pos.mpr ha
  have h' := ht.trans ha
  field_simp
  ring

theorem nested (x : ℕ → ℝ) (r e : ℝ) (hr : 0 ≤ r)
    (hx : ∀ i, x (i+1) ≤ e+r*x i) (n : ℕ) :
    x n ≤ e*(∑ i ∈ Finset.range n, r^i) + r^n*x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (hx n).trans ?_
    have hg : (∑ i ∈ Finset.range (n+1), r^i) =
        1+r*(∑ i ∈ Finset.range n, r^i) := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero,add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hg,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hr]

theorem smallMove {U l r t : ℝ} (hu : 0 ≤ U) (hl : -U ≤ l) (hr : -U ≤ r)
    (ht : t ≤ 1/10) : 3*U ≤ 10*(U-t*U)+3*l+3*r := by
  nlinarith [mul_le_mul_of_nonneg_right ht hu]

theorem opposingTap {c l r : ℝ} (hr : r ≤ 1) (ht : c+2*l+1-r ≤ 0) :
    l ≤ -c/2 := by linarith

theorem stationaryRoot (s : ℝ) (hs : 0 < s) :
    1-(1-s^2)*(1/(2*(1+s)))=(1+s)/2 ∧
    1-(1-s^2)*(1/(2*(1+s))+1/2)=s*(1+s)/2 := by
  constructor <;> field_simp <;> ring

theorem terminalContraction {u v w : ℝ} (h : 9*u ≤ 7*max v w) :
    u ≤ 7/9*max v w := by linarith

theorem toeplitz (r z : ℝ) (h : 1 < z) :
    z^2*(1-r*0)-z=z*(z-1) ∧
    z^2*(-r)+z*r^2= -(z*(z-1))*(r*(z-r)/(z-1)) := by
  have ha := sub_pos.mpr h
  constructor
  · ring
  · field_simp
    ring

theorem stencil (r z : ℝ) (n : ℕ) :
    let t := fun i : ℕ => z^2*(r^2)^i-z*r^i
    t (n+2)-(r+r^2)*t (n+1)+r^3*t n=0 := by
  dsimp
  simp only [pow_add,pow_one]
  ring

theorem activeStep (a b t : ℝ) (ht : 0 < t) :
    let v := -a/9
    let z := (b+7*v)/(16*t)
    9*v = -a ∧ 7*v-16*t*z = -b := by
  dsimp
  constructor
  · ring
  · field_simp
    ring

theorem inactiveStep (a b : ℝ) :
    let u := (7*a-9*b)/32
    let v := (7*b-9*a)/32
    7*u+9*v = -a ∧ 9*u+7*v = -b := by
  dsimp
  constructor <;> ring

#print axioms patchJump
#print axioms nested
#print axioms smallMove
#print axioms opposingTap
#print axioms stationaryRoot
#print axioms terminalContraction
#print axioms toeplitz
#print axioms stencil
#print axioms activeStep
#print axioms inactiveStep

end Filter84.Local84
end
