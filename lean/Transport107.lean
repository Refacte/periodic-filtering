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
namespace Filter107.Transport107
set_option maxHeartbeats 2000000

theorem fastBackward (u : ℕ → ℝ) (N : ℕ) (q B : ℝ) (hq : 0 ≤ q)
    (hN : u N ≤ B) (step : ∀ j < N, u j ≤ q*u (j+1)+(1-q)*B) :
    ∀ j ≤ N, u j ≤ B := by
  induction N with
  | zero => simpa using hN
  | succ N ih =>
    have hl : u N ≤ B := by
      have he := step N (Nat.lt_succ_self _)
      nlinarith [mul_le_mul_of_nonneg_left hN hq]
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with e | l
    · exact e.symm ▸ hN
    · exact ih hl (fun i hi => step i (Nat.lt_succ_of_lt hi)) j (Nat.le_of_lt_succ l)

theorem slowForward (u : ℕ → ℝ) (N : ℕ) (q B : ℝ) (hq : 0 ≤ q)
    (h0 : u 0 ≤ B) (step : ∀ j < N, u (j+1) ≤ q*u j+(1-q)*B) :
    u N ≤ B := by
  induction N with
  | zero => exact h0
  | succ N ih =>
    have h := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    nlinarith [step N (Nat.lt_succ_self _), mul_le_mul_of_nonneg_left h hq]

theorem projected (a b c d X Y : ℝ) (h : 2*(a*c+b*d)=1) :
    2*c*(a*X+b*Y)-2*b*(c*Y-d*X)=X ∧
    2*d*(a*X+b*Y)+2*a*(c*Y-d*X)=Y := by
  constructor
  · linear_combination X*h
  · linear_combination Y*h

theorem normalizedContraction (r W V x y b : ℝ)
    (h0 : 0 ≤ r) (h1 : 0 ≤ V) (h3 : x ≤ y)
    (h4 : V ≤ b*W) (h5 : 0 ≤ y) :
    r*V*x ≤ (r*b)*W*y := by
  calc
    _ ≤ r*V*y := mul_le_mul_of_nonneg_left h3 (mul_nonneg h0 h1)
    _ ≤ r*(b*W)*y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 h0) h5
    _ = _ := by ring

theorem centeredIdentity (u a b c d v w : ℝ) (h : 2*(a*c+b*d)=1) :
    2*(a*(v+c*u)+b*(w+d*u))=2*(a*v+b*w)+u := by
  linear_combination u*h

theorem scaledError (x z e f : ℝ) (h : |x+z| ≤ e) (he : e ≤ f) :
    |x|-f ≤ |z| := by
  have h1 : |x| ≤ |x+z| + |z| := by simpa using abs_sub_le (x+z) 0 z
  linarith

#print axioms fastBackward
#print axioms slowForward
#print axioms projected
#print axioms normalizedContraction
#print axioms centeredIdentity
#print axioms scaledError

end Filter107.Transport107
end
