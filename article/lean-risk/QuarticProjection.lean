import QuarticSitesScale
import MatchedProjection
namespace Periodic.QuarticProjection
open QuarticSites MatchedOrbit
noncomputable section
set_option maxHeartbeats 1000000
variable {v r : ℝ} {s : ℕ}

theorem forward (hv : 0 ≤ v) (i : ℕ) (hz : 0 ≤ x v (6+i)) :
    leftHeight i ^ 2 ≤ v := by
  have h := MatchedProjection.forward_weight hv (6+i)
  rw [neg,min_eq_right hz,abs_of_neg (CriticalChains.left _).2] at h
  unfold leftHeight
  linarith only [h]

theorem reverse (hv : 0 ≤ v) (hr : 0 < r) (hu : r ≤ 23/10)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r - x v s ≤ 5*v/8)
    (i : ℕ) (hn : x v (s-(9+i)) ≤ 0) :
    rightHeight r i ^ 2 ≤ 1.3*v := by
  have h := (MatchedProjection.backward hv hr hz hzr hd (9+i)).2
  rw [pos,max_eq_right hn,sub_zero] at h
  have hc := QuarticSitesScale.right hr hu i
  unfold QuarticSitesScale.c rightHeight at hc
  unfold rightHeight
  linarith only [mul_le_mul_of_nonneg_right hc hv,
    mul_le_mul_of_nonneg_left h (show 0 ≤ CriticalChains.b r (9+i) from (right_pos hr i).le)]

theorem forward_site (hv : 0 ≤ v) (i : ℕ) (hn : x v (6+i) ≤ 0) :
    |x v (6+i)| ≤ leftHeight i := by
  have h := (MatchedProjection.forward hv (6+i)).1
  rw [neg,min_eq_left hn] at h
  rw [abs_of_nonpos hn]
  exact neg_le_neg h

theorem reverse_site (hv : 0 ≤ v) (hr : 0 < r)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r - x v s ≤ 5*v/8)
    (i : ℕ) (hn : 0 ≤ x v (s-(9+i))) :
    |x v (s-(9+i))| ≤ rightHeight r i := by
  have h := (MatchedProjection.backward hv hr hz hzr hd (9+i)).1
  rw [pos,max_eq_left hn] at h
  rw [abs_of_nonneg hn]
  exact h

#print axioms forward
#print axioms reverse
#print axioms forward_site
#print axioms reverse_site
end
end Periodic.QuarticProjection

