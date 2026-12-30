import MatchedFirstSum
import MatchedPoint
namespace Periodic.MatchedWindow
noncomputable section
open Real Finset Periodic.MatchedCell Periodic.MatchedOrbit
set_option maxHeartbeats 1200000
variable {v : ℝ} {j J : ℕ}

theorem window (hv : 0 < v) (hu : v ≤ 1/2) (hj : 1 ≤ j)
    (hz : 1 ≤ x v j) (hZ : x v j ≤ 7/4)
    (hl : j+2 ≤ J) (hr : J ≤ j+3) (hcase : J=j+3 → x v j ≤ 13/10) :
    (J:ℝ) < 2*π/√v ∧ 2*π/√v < (J:ℝ)+3 := by
  have hs : 21/100 ≤ ∑ i ∈ range j, E v (x v i) ∧
      ∑ i ∈ range j, E v (x v i) ≤ 31/100+4/9*(x v j+1/2) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact MatchedFirstSum.sums hv hu n
  have h := MatchedIdentity.elementary hv (show 0 < x v j by linarith)
  have hl' : (j:ℝ)+2 ≤ J := by exact_mod_cast hl
  constructor
  · by_cases he : J=j+3
    · have hr' : (J:ℝ) = (j:ℝ)+3 := by exact_mod_cast he
      linarith [MatchedPoint.lower hv hu hz (hcase he),hs.1]
    · have hr' : (J:ℝ) ≤ (j:ℝ)+2 := by exact_mod_cast (show J ≤ j+2 by omega)
      linarith [MatchedPoint.lower hv hu hz hZ,hs.1]
  · linarith [MatchedPoint.upper hv hz hZ,hs.2]

#print axioms window
end
end Periodic.MatchedWindow
