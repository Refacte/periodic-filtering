import MatchedProjection
import MatchedLimits
import MatchedZero
namespace Periodic.MatchedSums
open MatchedOrbit MatchedProjection MatchedLimits CriticalChains Finset Filter
noncomputable section
set_option maxHeartbeats 1200000
variable {r v : ℝ} {s : ℕ}

theorem negative_cell (hv : 0 ≤ v) (i : ℕ) :
    |R0 (neg v i) - R0 (a i)| ≤ 7/12*v*(a i)^2 := by
  apply (MatchedZero.left (left i).1 (forward hv i).1 (min_le_right _ _)).trans
  have h := mul_le_mul_of_nonneg_left (forward_weight hv i) (sq_nonneg |a i|)
  rw [sq_abs] at h
  rw [pow_succ, sq_abs]
  linarith only [h]

theorem positive_cell (hv : 0 ≤ v) (hr : 0 < r) (hu : r ≤ 23/10)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r - x v s ≤ 5*v/8) (i : ℕ) :
    |R0 (pos v s (i+1)) - R0 (b r (i+1))| ≤ 13/16*v*(b r (i+1))^2 := by
  apply (MatchedZero.right (show 0 ≤ pos v s (i+1) from le_max_right _ _)
    (backward hv hr hz hzr hd (i+1)).1).trans
  linarith only [mul_le_mul_of_nonneg_left (backward_weight hv hr hu hz hzr hd i)
    (sq_nonneg (b r (i+1)))]

theorem negative_sum (hv : 0 ≤ v) (n : ℕ) :
    |∑ i ∈ range n, (R0 (neg v i) - R0 (a i))| ≤ 7/6*v := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => negative_cell hv i)).trans
  rw [← mul_sum, negative_squares]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hv (left n).2.le]

theorem positive_sum (hv : 0 ≤ v) (hr : 0 < r) (hu : r ≤ 23/10)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r - x v s ≤ 5*v/8) (n : ℕ) :
    |∑ i ∈ range n, (R0 (pos v s (i+1)) - R0 (b r (i+1)))| ≤ 13/8*v*r := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => positive_cell hv hr hu hz hzr hd i)).trans
  rw [← mul_sum, positive_squares hr]
  linarith only [mul_nonneg hv (reverse_step hr n).1.le]

/-- A single estimate at every length n at least s pays for both
    the comparison within the physical chain and the two critical tails. -/
theorem finite (hv : 0 ≤ v) (hr : 0 < r) (hu : r ≤ 23/10)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r - x v s ≤ 5*v/8)
    {n : ℕ} (hn : s ≤ n) :
    |(∑ i ∈ range s, R0 (x v i)) - paired r n| ≤ 7/6*v + 13/8*v*r := by
  rw [← extend hv hz hn, paired, ← sum_sub_distrib]
  simp_rw [add_sub_add_comm (R0 (neg v _)) (R0 (pos v s _))]
  rw [sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (negative_sum hv n)
    (positive_sum hv hr hu hz hzr hd n))

theorem infinite (hv : 0 ≤ v) (hr : 0 < r) (hu : r ≤ 23/10)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r - x v s ≤ 5*v/8) :
    |(∑ i ∈ range s, R0 (x v i)) - full r| ≤ 7/6*v + 13/8*v*r := by
  have ht := MatchedLimits.limit hr (show r ≤ 4 by linarith)
  apply le_of_tendsto ((ht.const_sub _).abs)
  filter_upwards [eventually_ge_atTop s] with n hn
  exact finite hv hr hu hz hzr hd hn

#print axioms negative_cell
#print axioms positive_cell
#print axioms negative_sum
#print axioms positive_sum
#print axioms finite
#print axioms infinite
end
end Periodic.MatchedSums

