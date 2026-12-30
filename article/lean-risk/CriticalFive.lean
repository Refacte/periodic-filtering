import CriticalPolynomial
import CriticalOmitted
import CriticalSeries
import CriticalTail
namespace Periodic.CriticalFive
open CriticalDegree CriticalTriangle CriticalChains CriticalLog CriticalTail
open CriticalPolynomial
noncomputable section
set_option maxHeartbeats 1000000

variable {r x : ℝ} {p : ℕ → ℝ} {m : ℕ}

theorem residual_bound (hp : Recurrence p m) (hm : 1 ≤ m) (hx : m*|x| ≤ 1) :
    |CriticalLog.residual (poly p m) x| ≤ 2*(m*|x|)^(m+2) := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : |x| ≤ m*|x| := le_mul_of_one_le_left (abs_nonneg x) h1
  have hE : |E x - trunc m x| ≤ (m*|x|)^(m+2) :=
    (CriticalSeries.taylor (he.trans hx) m).trans (pow_le_pow_left₀ (abs_nonneg x) he _)
  have hP := CriticalOmitted.omitted hp hm hx
  have h := abs_sub (E x - trunc m x) (poly p m (F x) - poly p m x - trunc m x)
  unfold CriticalLog.residual
  rw [show E x - poly p m (F x) + poly p m x =
    E x - trunc m x - (poly p m (F x) - poly p m x - trunc m x) by ring]
  linarith only [h, hP, hE]

theorem estimate (hp : Recurrence p m) (hm : 1 ≤ m) :
    LocalEstimate (poly p m) m := by
  intro x hx
  exact (residual_bound hp hm hx).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- The paired critical-tail estimate for the actual recursively generated
    polynomial. No local remainder or convergence hypotheses are needed. -/
theorem equation_five (hr : 0 < r) (hu : r ≤ 4) (hm : 1 ≤ m) :
    |phase r - center r (poly coeff m) (32*m)| ≤ 2*m*(1/8:ℝ)^m :=
  CriticalTail.equation_five hr hu (estimate (rows m) hm) (continuous _ _)

theorem sharpened (hr : 0 < r) (hu : r ≤ 4) (hm : 1 ≤ m) :
    |phase r - center r (poly coeff m) (32*m)| ≤ 3/2*m*(1/8:ℝ)^m :=
  CriticalTail.sharpened hr hu (estimate (rows m) hm) (continuous _ _)

#print axioms residual_bound
#print axioms estimate
#print axioms equation_five
#print axioms sharpened
end
end Periodic.CriticalFive

