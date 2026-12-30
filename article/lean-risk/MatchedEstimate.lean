import MatchedTight
import MatchedResidual
namespace Periodic.MatchedEstimate
open MatchedOrbit MatchedProjection MatchedLimits MatchedCell Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {r v : ℝ} {s : ℕ}

def physical (v : ℝ) (s : ℕ) := ∑ i ∈ range s, R v (x v i)

theorem parameter (hv : 0 < v) (s : ℕ) :
    |physical v s - (∑ i ∈ range s, R0 (x v i))| ≤ 23/24*v*(x v s+1) := by
  have h (i : ℕ) : |R v (x v i)-R0 (x v i)| ≤ 23/48*v*((x v i)^2+v) := by
    apply (MatchedResidual.sharp hv (MatchedOrbit.floor hv.le i)).trans
    linarith only [sq_nonneg v]
  unfold physical
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [← mul_sum, energy]
  exact le_of_eq (by ring)

theorem detailed (hv : 0 < v) (hr : 0 < r) (hu : r ≤ 23/10)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r-x v s ≤ 5*v/8) :
    |physical v s - full r| ≤ 23/24*v*(x v s+1) + (7/12*v + 91/96*v*r) :=
  (abs_sub_le _ _ _).trans (add_le_add (parameter hv s) (MatchedTight.limit hv.le hr hu hz hzr hd))

theorem six (hv : 0 < v) (hr : 0 < r) (hu : r ≤ 23/10)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r-x v s ≤ 5*v/8) :
    |physical v s - full r| < 6*v := by
  apply lt_of_le_of_lt (detailed hv hr hu hz hzr hd)
  linarith only [mul_le_mul_of_nonneg_left (hzr.trans hu) hv.le,
    mul_le_mul_of_nonneg_left hu hv.le, hv]

theorem fifteen (hv : 0 < v) (hr : 0 < r) (hu : r ≤ 23/10)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r-x v s ≤ 5*v/8) :
    |physical v s - full r| < 15*v :=
  (six hv hr hu hz hzr hd).trans (by linarith)

#print axioms parameter
#print axioms detailed
#print axioms six
#print axioms fifteen
end
end Periodic.MatchedEstimate

