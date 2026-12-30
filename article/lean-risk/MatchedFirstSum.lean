import MatchedFirst
import MatchedIdentity
namespace Periodic.MatchedFirstSum
noncomputable section
open Real Finset Periodic.MatchedCell Periodic.MatchedOrbit
set_option maxHeartbeats 1200000
variable {v : ℝ}

theorem sums (hv : 0 < v) (hu : v ≤ 1/2) (n : ℕ) :
    21/100 ≤ ∑ i ∈ range (n+1), E v (x v i) ∧
    ∑ i ∈ range (n+1), E v (x v i) ≤ 31/100+4/9*(x v (n+1)+1/2) := by
  induction n with
  | zero =>
    rw [sum_range_succ,sum_range_zero,zero_add,step,init]
    exact ⟨(MatchedFirst.first hv hu).1, by linarith [(MatchedFirst.first hv hu).2]⟩
  | succ n ih =>
    have hx : -(1/2) ≤ x v (n+1) := by
      rw [step]
      nlinarith [sq_nonneg (x v n+1)]
    rw [sum_range_succ,step v (n.succ)]
    constructor
    · exact le_add_of_le_of_nonneg ih.1 (MatchedEnergy.coarse hv (by linarith : -1 ≤ x v n.succ)).1
    · linarith [MatchedFirst.later hv hx,ih.2]

#print axioms sums
end
end Periodic.MatchedFirstSum
