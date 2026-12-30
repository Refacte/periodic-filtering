import MatchedEnergy
namespace Periodic.MatchedResidual
noncomputable section
open Real Periodic.MatchedCell Periodic.MatchedEnergy
set_option maxHeartbeats 1500000
variable {v x : ℝ}

theorem identity (v x : ℝ) :
    R v x - CriticalLog.residual B x =
      E v x - CriticalLog.E x - v/24 + (2*x^2*v+v^2)/48 - v*(L v x-x)/12 := by
  unfold R CriticalLog.residual CriticalChains.F B
  ring

/-- A signed form of (4). The sharper lower estimate uses cancellation
between the v² term of the quadratic and the upper logarithm bound. -/
theorem signed (hv : 0 < v) (hx : -1 ≤ x) :
    -(23/48)*v*x^2-v^2/160 ≤ R v x-CriticalLog.residual B x ∧
    R v x-CriticalLog.residual B x ≤ v*x^2/12+v^2/48 := by
  obtain ⟨a,b⟩ := energy_error hv hx
  have hl := mul_le_mul_of_nonneg_left (log_lower hv hx) hv.le
  have hu := mul_le_mul_of_nonneg_left (log_upper hv x) hv.le
  rw [identity]
  constructor <;> linarith

theorem sharp (hv : 0 < v) (hx : -1 ≤ x) :
    |R v x - CriticalLog.residual B x| ≤ v*(23*x^2+v)/48 := by
  obtain ⟨a,b⟩ := signed hv hx
  rw [abs_le]
  constructor <;> linarith [sq_nonneg v,mul_nonneg hv.le (sq_nonneg x)]

theorem bound (hv : 0 < v) (hx : -1 ≤ x) :
    |R v x - CriticalLog.residual B x| ≤ v*(x^2+v) := by
  exact (sharp hv hx).trans (by linarith [sq_nonneg v,mul_nonneg hv.le (sq_nonneg x)])

#print axioms identity
#print axioms signed
#print axioms sharp
#print axioms bound
end
end Periodic.MatchedResidual
