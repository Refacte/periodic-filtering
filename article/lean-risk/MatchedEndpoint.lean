import MatchedEdge
import MatchedAtan
namespace Periodic.MatchedEndpoint
noncomputable section
open Real Periodic.MatchedCell Periodic.MatchedEdge Periodic.MatchedAtan
set_option maxHeartbeats 1500000
variable {v z r : ℝ}

theorem coarse (hv : 0 < v) (hu : v ≤ 1/10) (hz : 4/5 ≤ z) (hr : z ≤ 23/10) :
    1 ≤ H v z ∧ H v z ≤ 6 := by
  have hp : 0 < z := by linarith
  obtain ⟨a,b⟩ := angular hv hz
  obtain ⟨l,u⟩ := window hv hz hr
  have hh : 2/z ≤ 5/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hl : 20/23 ≤ 2/z := (le_div_iff₀ hp).mpr (by linarith)
  change 1 ≤ A v z - log ((z^2+v)/(1+v))/2 ∧ A v z - log ((z^2+v)/(1+v))/2 ≤ 6
  constructor <;> linarith

theorem split (v : ℝ) (hz : 4/5 ≤ z) :
    H v z - (2+CriticalLog.D z) =
    -(2+2/z-A v z) - (log ((z^2+v)/(1+v))-2*log z)/2 := by
  unfold H CriticalLog.D A
  rw [abs_of_pos (by linarith : 0 < z)]
  ring

/-- Keep the angular deficit and the reverse-endpoint displacement on
opposite sides. The logarithmic term need only be bounded once. -/
theorem signed (hv : 0 < v) (hz : 4/5 ≤ z) (h : z ≤ r) (hr : r ≤ 23/10)
    (he : r-z ≤ 5*v/8) :
    -3*v ≤ H v z - (2+CriticalLog.D r) + B z - B r + v/12 * log ((z^2+v)/(1+v)) ∧
    H v z - (2+CriticalLog.D r) + B z - B r + v/12 * log ((z^2+v)/(1+v)) ≤ 11/3*v := by
  obtain ⟨a,b⟩ := angular hv hz
  obtain ⟨c,d⟩ := correction hv hz
  obtain ⟨e,f⟩ := D_delta hz h
  obtain ⟨g,k⟩ := abs_le.mp (B_delta hz h hr)
  obtain ⟨l,u⟩ := window hv hz (h.trans hr)
  have hl := mul_le_mul_of_nonneg_left l hv.le
  have hu := mul_le_mul_of_nonneg_left u hv.le
  constructor <;> linarith only [a,b,c,d,e,f,g,k,hl,hu,he,split v hz,hv]

theorem sharp (hv : 0 < v) (_hu : v ≤ 1/10) (hz : 4/5 ≤ z) (h : z ≤ r) (hr : r ≤ 23/10)
    (he : r-z ≤ 5*v/8) :
    |H v z - (2+CriticalLog.D r) + B z - B r + v/12 * log ((z^2+v)/(1+v))| ≤ 4*v := by
  obtain ⟨a,b⟩ := signed hv hz h hr he
  rw [abs_le]
  constructor <;> linarith

theorem bound (hv : 0 < v) (hu : v ≤ 1/10) (hz : 4/5 ≤ z) (h : z ≤ r) (hr : r ≤ 23/10)
    (he : r-z ≤ 5*v/8) :
    |H v z - (2+CriticalLog.D r) + B z - B r + v/12 * log ((z^2+v)/(1+v))| ≤ 8*v :=
  (sharp hv hu hz h hr he).trans (by linarith)

#print axioms coarse
#print axioms split
#print axioms signed
#print axioms sharp
#print axioms bound
end
end Periodic.MatchedEndpoint
