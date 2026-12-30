import MatchedOrbit
import MatchedAngle
namespace Periodic.MatchedIdentity
open MatchedOrbit MatchedCell Finset Real
noncomputable section
set_option maxHeartbeats 1200000
variable {v : ℝ} {s : ℕ}

theorem logs (hv : 0 < v) (s : ℕ) :
    (∑ i ∈ range s, L v (x v i)) = log (((x v s)^2+v)/(1+v)) := by
  rw [log_div (by positivity) (by positivity)]
  induction s with
  | zero => simp [init]
  | succ s ih =>
    rw [sum_range_succ, ih, MatchedAngle.log_step hv, step]
    ring

theorem angles (hv : 0 < v) (s : ℕ) :
    (∑ i ∈ range s, E v (x v i)) =
    2/√v * (arctan (x v s/√v) - arctan (-1/√v)) +
      (∑ i ∈ range s, L v (x v i))/2 - s := by
  induction s with
  | zero => simp [init]
  | succ s ih =>
    rw [sum_range_succ, ih, sum_range_succ, (MatchedAngle.cell hv (MatchedOrbit.floor hv.le s)).2,
      step, Nat.cast_succ]
    ring

theorem elementary (hv : 0 < v) (hz : 0 < x v s) :
    2*π/√v = s + H v (x v s) + ∑ i ∈ range s, E v (x v i) := by
  rw [angles hv, logs hv, MatchedAngle.endpoint hv hz]
  ring

theorem compensation (v : ℝ) (s : ℕ) :
    (∑ i ∈ range s, R v (x v i)) =
      (∑ i ∈ range s, E v (x v i)) - B (x v s) + B (-1) +
      s*v/12 - v/12 * (∑ i ∈ range s, L v (x v i)) := by
  induction s with
  | zero => simp [init]
  | succ s ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ, R, step, Nat.cast_succ]
    ring

theorem physical (hv : 0 < v) (hz : 0 < x v s) :
    2*π/√v = s + H v (x v s) + B (x v s) - B (-1) - s*v/12 +
      v/12 * log (((x v s)^2+v)/(1+v)) + (∑ i ∈ range s, R v (x v i)) := by
  rw [elementary hv hz, compensation, logs hv]
  ring

#print axioms logs
#print axioms angles
#print axioms elementary
#print axioms compensation
#print axioms physical
end
end Periodic.MatchedIdentity

