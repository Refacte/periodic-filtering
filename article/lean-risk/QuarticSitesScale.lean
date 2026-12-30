import QuarticSites
namespace Periodic.QuarticSitesScale
open QuarticSites CriticalChains
noncomputable section
set_option maxHeartbeats 1200000
variable {r : ℝ}

def c (i : ℕ) : ℝ := 5/8 + (i:ℝ)/2

theorem positive (i : ℕ) : 0 < c i := by unfold c; positivity
theorem next (i : ℕ) : c (i+1) = c i + 1/2 := by unfold c; push_cast; ring

theorem left (i : ℕ) : leftHeight i * c (6+i) ≤ 1.3 := by
  have h := (le_div_iff₀ (left_pos i)).mp (left_recip (6+i))
  unfold c
  linarith only [h,left_pos i]

theorem right (hr : 0 < r) (hu : r ≤ 23/10) (i : ℕ) :
    rightHeight r i * c (9+i) ≤ 1.3 := by
  induction i with
  | zero =>
    have h : c (9+0) = 41/8 := by norm_num [c]
    rw [h]
    linarith only [right_start hr hu]
  | succ i ih =>
    have hp := right_pos hr (i+1)
    have h := (right_dec hr (show 0 ≤ i+1 by omega)).trans (right_start hr hu)
    have h' : rightHeight r i ≤ 1.3*rightHeight r (i+1) := by
      linarith only [right_edge hr i,mul_le_mul_of_nonneg_right h hp.le,hp]
    rw [← Nat.add_assoc,next]
    apply le_of_mul_le_mul_right _ (show 0 < 1+rightHeight r (i+1)/2 by positivity)
    linarith only [h',ih,congrArg (fun u : ℝ => u*c (9+i)) (right_edge hr i),
      right_edge hr i]

theorem longer (i : ℕ) : c 0 ≤ c i := by
  unfold c
  simp only [Nat.cast_zero,zero_div,add_zero]
  linarith [(show (0:ℝ) ≤ i by positivity)]

theorem growth (i p : ℕ) : c 0^(p+1) + i/2*(c i)^p ≤ c i^(p+1) := by
  have h : c i = c 0 + i/2 := by norm_num [c]
  have h' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (positive 0).le (longer i) p) (positive 0).le
  rw [pow_succ,pow_succ]
  linarith only [h',congrArg (fun u : ℝ => u*c i^p) h]

theorem fourth (i : ℕ) : 120*c 0^7 + 60*i*c i^6 ≤ 120*c i^7 := by
  linarith only [growth i 6]

#print axioms positive
#print axioms next
#print axioms left
#print axioms right
#print axioms longer
#print axioms growth
#print axioms fourth
end
end Periodic.QuarticSitesScale

