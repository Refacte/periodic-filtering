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
namespace Filter86.Energy86
set_option maxHeartbeats 1200000

def Q (x y : ℝ) := 5/2*(x^2+y^2)+3*x*y

theorem ground (x y : ℝ) :
    Q x y = 2*(x^2-y^2)+(x+3*y)^2/2 := by unfold Q; ring

theorem coercivity (x y : ℝ) : x^2+y^2 ≤ Q x y := by
  unfold Q; nlinarith [sq_nonneg (x+y)]

theorem reflected (x : ℝ) : Q x (-x/3) = 2*(x^2-(-x/3)^2) := by
  rw [ground]; ring

theorem outward (u : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, Q (u i) (u (i+1))) =
    2*((u 0)^2-(u n)^2) + (∑ i ∈ Finset.range n, (u i+3*u (i+1))^2/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ground]
    ring

theorem anchored (u : ℕ → ℝ) (n : ℕ) :
    2*((u 0)^2-(u n)^2) ≤ ∑ i ∈ Finset.range n, Q (u i) (u (i+1)) := by
  rw [outward]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)

theorem costBoth (u v : ℕ → ℝ) (n : ℕ) (h : u 0 = v 0) :
    4*(u 0)^2-2*((u n)^2+(v n)^2) ≤
    (∑ i ∈ Finset.range n, Q (u i) (u (i+1))) +
    (∑ i ∈ Finset.range n, Q (v i) (v (i+1))) := by
  have hv := anchored v n
  rw [← h] at hv
  linarith [anchored u n]

theorem blockMinimum {t u : ℝ} (ht : 0 < t) (ht' : t < 1) :
    1 ≤ (u-1)^2/t + u^2/(1-t) := by
  have hh : 0 < 1-t := by linarith
  field_simp
  nlinarith [sq_nonneg (u+t-1)]

theorem blockEquality {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (1-t-1)^2/t+(1-t)^2/(1-t)=1 := by
  have hh : 0 < 1-t := by linarith
  field_simp
  ring

theorem blockRelation {B v x y z w : ℝ}
    (h : z = B*(1-v)+v*x) (g : w = B*(1-v)+v*y) :
    w-z = v*(y-x) := by rw [h,g]; ring

theorem blockSeparation {v x y z w d : ℝ} (h : w-z = v*(y-x)) (hv : 1/2 ≤ v)
    (hd : d ≤ |y-x|) : d/2 ≤ |w-z| := by
  rw [h, abs_mul, abs_of_nonneg (by linarith : 0 ≤ v)]
  nlinarith [abs_nonneg (y-x)]
#print axioms ground
#print axioms coercivity
#print axioms reflected
#print axioms outward
#print axioms anchored
#print axioms costBoth
#print axioms blockMinimum
#print axioms blockEquality
#print axioms blockRelation
#print axioms blockSeparation

end Filter86.Energy86
end
