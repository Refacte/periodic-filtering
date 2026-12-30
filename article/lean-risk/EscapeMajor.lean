import EscapeShadow
import Mathlib.Algebra.Polynomial.Eval.Degree
namespace Periodic.EscapeMajor
noncomputable section
open Polynomial Finset Periodic.EscapeOrbit
set_option maxHeartbeats 1000000
variable {x v t ρ : ℝ} {j m : ℕ}

/-- Polynomial in the formal step size, with fixed initial coordinate x = Y−1. -/
def orbit (v x : ℝ) : ℕ → Polynomial ℝ
  | 0 => C x
  | j+1 => orbit v x j + X * ((orbit v x j ^ 2 + C v) * C (1/2))

def cut (p : Polynomial ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m+1), p.coeff i

theorem zero (v x : ℝ) (j : ℕ) : (orbit v x j).coeff 0 = x := by
  induction j with
  | zero => simp [orbit]
  | succ j ih => simp [orbit, ih]

theorem coefficient (v x : ℝ) (j i : ℕ) :
    (orbit v x (j+1)).coeff (i+1) = (orbit v x j).coeff (i+1) +
      ((∑ r ∈ Finset.range (i+1), (orbit v x j).coeff r * (orbit v x j).coeff (i-r))
        + (if i = 0 then v else 0))/2 := by
  rw [orbit, coeff_add, coeff_X_mul, coeff_mul_C, coeff_add, sq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_C]
  ring

theorem eval_step (v x t : ℝ) (j : ℕ) :
    (orbit v x (j+1)).eval t = (orbit v x j).eval t +
      t*((orbit v x j).eval t ^ 2 + v)/2 := by
  rw [orbit]
  simp only [eval_add, eval_mul, eval_X, eval_pow, eval_C]
  ring

theorem translate (v x : ℝ) (j : ℕ) :
    (orbit v x j).eval 1 + 1 = (f v)^[j] (x+1) := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih, eval_step, f]
    ring

#print axioms zero
#print axioms coefficient
#print axioms eval_step
#print axioms translate
end
end Periodic.EscapeMajor
