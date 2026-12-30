import MatchedEstimate
import MatchedIdentity
import MatchedEndpoint
namespace Periodic.MatchedBalance
open MatchedOrbit MatchedProjection MatchedLimits MatchedCell Finset Real
noncomputable section
set_option maxHeartbeats 1200000
variable {v r : ℝ} {s : ℕ}

/-- Keep the smaller upper side of the local estimate in the sum. -/
theorem upper (hv : 0 < v) (s : ℕ) :
    MatchedEstimate.physical v s - (∑ i ∈ range s, R0 (x v i)) ≤ v/6*(x v s+1) := by
  have h (i : ℕ) : R v (x v i)-R0 (x v i) ≤ v/12*((x v i)^2+v) := by
    apply (MatchedResidual.signed hv (MatchedOrbit.floor hv.le i)).2.trans
    linarith only [sq_nonneg v]
  unfold MatchedEstimate.physical
  rw [← sum_sub_distrib]
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [← mul_sum, energy]
  exact le_of_eq (by ring)

theorem comparison (hv : 0 < v) (hr : 0 < r) (hu : r ≤ 23/10)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r-x v s ≤ 5*v/8) :
    -6*v < MatchedEstimate.physical v s - full r ∧
    MatchedEstimate.physical v s - full r < 10/3*v := by
  obtain ⟨hl,_⟩ := abs_lt.mp (MatchedEstimate.six hv hr hu hz hzr hd)
  have h := (abs_le.mp (MatchedTight.limit hv.le hr hu hz hzr hd)).2
  constructor
  · linarith only [hl]
  · linarith only [h, upper hv s, mul_le_mul_of_nonneg_left hu hv.le,
      mul_le_mul_of_nonneg_left (hzr.trans hu) hv.le, hv]

theorem elementary (hv : 0 < v) (hu : v ≤ 1/10) (hz : 4/5 ≤ x v s)
    (hr : x v s ≤ 23/10) :
    (s:ℝ)+2-1 ≤ 2*π/√v ∧ 2*π/√v ≤ (s:ℝ)+2+8 := by
  obtain ⟨ha,hb⟩ := MatchedEndpoint.coarse hv hu hz hr
  have he := MatchedIdentity.elementary hv (show 0 < x v s by linarith)
  have hl : 0 ≤ ∑ i ∈ range s, E v (x v i) :=
    sum_nonneg fun i _ => (MatchedEnergy.coarse hv (MatchedOrbit.floor hv.le i)).1
  have hh : (∑ i ∈ range s, E v (x v i)) ≤ x v s+1 := by
    have h (i : ℕ) : E v (x v i) ≤ ((x v i)^2+v)*(1/2) := by
      linarith only [(MatchedEnergy.coarse hv (MatchedOrbit.floor hv.le i)).2, hv]
    apply (sum_le_sum (fun i _ => h i)).trans
    rw [← sum_mul, energy]
    linarith
  constructor <;> linarith

theorem signed (hv : 0 < v) (hz : 4/5 ≤ x v s)
    (hzr : x v s ≤ r) (hr : r ≤ 23/10) (hd : r-x v s ≤ 5*v/8) :
    -9*v < 2*π/√v - (s+2:ℝ) - CriticalLog.phase r + s*v/12 ∧
    2*π/√v - (s+2:ℝ) - CriticalLog.phase r + s*v/12 < 7*v := by
  have hz0 : 0 < x v s := by linarith
  obtain ⟨hl,hu⟩ := comparison hv (hz0.trans_le hzr) hr hz0.le hzr hd
  obtain ⟨hl',hu'⟩ := MatchedEndpoint.signed hv hz hzr hr hd
  unfold MatchedEstimate.physical full at hl hu
  have he := MatchedIdentity.physical hv hz0
  constructor <;> linarith only [he,hl,hu,hl',hu']

#print axioms upper
#print axioms comparison
#print axioms elementary
#print axioms signed
end
end Periodic.MatchedBalance

