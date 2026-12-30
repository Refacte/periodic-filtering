import MatchedSums
namespace Periodic.MatchedTight
open MatchedOrbit MatchedProjection MatchedLimits CriticalChains Finset Filter
noncomputable section
set_option maxHeartbeats 1100000
variable {r v : ℝ} {s : ℕ}

/-- Retain a uniform part of the initial positive reciprocal. -/
theorem initial_slack (hr : 0 < r) (hu : r ≤ 23/10) (i : ℕ) :
    (i:ℝ) + 5/4 ≤ (7/2)/b r i := by
  induction i with
  | zero =>
    rw [b, Nat.cast_zero, le_div_iff₀ hr]
    linarith
  | succ i ih =>
    obtain ⟨hp,hq,he⟩ := reverse_step hr i
    have hstep : (7/2)/b r i + 1 ≤ (7/2)/b r (i+1) := by
      field_simp
      rw [← he, F]
      have hh := positive_size hr hu i
      nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (b r (i+1)))]
    rw [Nat.cast_succ]
    linarith

theorem weight (hv : 0 ≤ v) (hr : 0 < r) (hu : r ≤ 23/10)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r-x v s ≤ 5*v/8) (i : ℕ) :
    b r i * (b r i - pos v s i) ≤ 7/4*v := by
  have hp := (reverse_step hr i).1
  have h := (le_div_iff₀ hp).mp (initial_slack hr hu i)
  have hh := mul_le_mul_of_nonneg_left (backward hv hr hz hzr hd i).2 hp.le
  linarith only [hh, mul_le_mul_of_nonneg_right h hv]

theorem positive (hv : 0 ≤ v) (hr : 0 < r) (hu : r ≤ 23/10)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r-x v s ≤ 5*v/8) (n : ℕ) :
    |∑ i ∈ range n, (R0 (pos v s (i+1))-R0 (b r (i+1)))| ≤ 91/96*v*r := by
  have hb (i : ℕ) :
      |R0 (pos v s (i+1))-R0 (b r (i+1))| ≤ 91/192*v*(b r (i+1))^2 := by
    apply (MatchedZero.right (show 0 ≤ pos v s (i+1) from le_max_right _ _)
      (backward hv hr hz hzr hd (i+1)).1).trans
    linarith only [mul_le_mul_of_nonneg_left (weight hv hr hu hz hzr hd (i+1))
      (sq_nonneg (b r (i+1)))]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => hb i)).trans
  rw [← mul_sum, positive_squares hr]
  linarith only [mul_nonneg hv (reverse_step hr n).1.le]

/-- The initial physical and critical points coincide, saving the
    first square, which is one. -/
theorem negative (hv : 0 ≤ v) (n : ℕ) :
    |∑ i ∈ range n, (R0 (neg v i)-R0 (a i))| ≤ 7/12*v := by
  cases n with
  | zero => simp; positivity
  | succ n =>
    have he : (∑ i ∈ range n, (a (i+1))^2) ≤ 1 := by
      have h := negative_squares (n+1)
      rw [sum_range_succ', show a 0 = -1 by rfl] at h
      linarith only [h, (left (n+1)).2]
    rw [sum_range_succ']
    have h0 : neg v 0 = a 0 := by norm_num [neg,init,a]
    rw [h0, sub_self, add_zero]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun i _ => MatchedSums.negative_cell hv (i+1))).trans
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) he

theorem limit (hv : 0 ≤ v) (hr : 0 < r) (hu : r ≤ 23/10)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r-x v s ≤ 5*v/8) :
    |(∑ i ∈ range s, R0 (x v i)) - full r| ≤ 7/12*v + 91/96*v*r := by
  have ht := MatchedLimits.limit hr (show r ≤ 4 by linarith)
  apply le_of_tendsto ((ht.const_sub _).abs)
  filter_upwards [eventually_ge_atTop s] with n hn
  rw [← extend hv hz hn, paired, ← sum_sub_distrib]
  simp_rw [add_sub_add_comm (R0 (neg v _)) (R0 (pos v s _))]
  rw [sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (negative hv n)
    (positive hv hr hu hz hzr hd n))

#print axioms initial_slack
#print axioms weight
#print axioms positive
#print axioms negative
#print axioms limit
end
end Periodic.MatchedTight

