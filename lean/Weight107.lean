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
namespace Filter107.Weight107
set_option maxHeartbeats 2000000

theorem incrementFloor (b c t δ : ℝ) (h : c ≤ t) (hd : δ ≤ min b c / 2)
    (ht : 0 ≤ δ) (v : ℝ) (hv : v^2 ≤ 1) :
    min b c / 2 ≤ min b t - δ*v^2 ∧ min b t - δ*v^2 ≤ b := by
  constructor
  · have hp : min b c ≤ min b t := min_le_min_left b h
    nlinarith
  · have := min_le_left b t
    nlinarith [mul_nonneg ht (sq_nonneg v)]

theorem ratioGap (u δ : ℝ) (h : 0 < u) (hd : 0 < δ) :
    0 < δ*u/(1+u)-δ*(u/2)/(1+u/2) := by
  rw [sub_pos]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_pos hd h]

theorem oldWeight (f g z d : ℝ) (h : g ≤ f - 2*d) (hp : z ≤ g+d) :
    z ≤ f-d := by linarith

theorem gapPayment (x y n m d : ℝ) (hm : 0 ≤ m) 
    (h : x ≤ y-d) :
    n*y + m*x ≤ (n+m)*y - m*d := by
  nlinarith [mul_le_mul_of_nonneg_left h hm]

theorem splitWeight (v n m d : ℝ) :
    Real.exp (v*(n+m)-m*d) = Real.exp (v*n)*Real.exp (v*m)*Real.exp (-(m*d)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem smallFactors (u : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (ha : ∀ i, u i ≤ (1-q)*q^i) (N : ℕ) :
    ∑ i ∈ range N, u i ≤ 1 := by
  have h : ∑ i ∈ range N, (1-q)*q^i = 1-q^N := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih, pow_succ]; ring
  have b := sum_le_sum (s:=range N) (fun i _ => ha i)
  rw [h] at b
  linarith [pow_nonneg hq N]

theorem absorb (x A C g : ℝ) (h : x ≤ A+C*(g*x)) (hp : C*g ≤ 1/2) (hx : 0 ≤ x) :
    x ≤ 2*A := by nlinarith [mul_le_mul_of_nonneg_right hp hx]

#print axioms incrementFloor
#print axioms ratioGap
#print axioms oldWeight
#print axioms gapPayment
#print axioms splitWeight
#print axioms smallFactors
#print axioms absorb

end Filter107.Weight107
end
