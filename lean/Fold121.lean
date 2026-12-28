import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Filter121.Fold
-- The Jacobian rows are written with w times the width derivative.
theorem pivot (a p g b w : ℝ) :
    (p+2)*(a*(g+(p-2)*b)-b) + (a*w^2*b+(p-2)*(a*g-b)) =
    2*p*(a*g-b)+a*b*(p^2+w^2-4) := by ring

-- Algebraic identity for the linear sweep followed by the fold residual.
theorem eliminate (h k r s δ ν b d g u v : ℝ)
    (state : s = r * δ + b)
    (solved : (h*r) * δ + k * ν = d - h*b)
    (solved' : (g*r) * δ + u * ν = v - g*b) :
    h*s+k*ν=d ∧ g*s+u*ν=v := by
  subst s
  constructor
  · rw [mul_add, ← mul_assoc, add_right_comm, solved, sub_add_cancel]
  · rw [mul_add, ← mul_assoc, add_right_comm, solved', sub_add_cancel]
#print axioms pivot
#print axioms eliminate
end Filter121.Fold
