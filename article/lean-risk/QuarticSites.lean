import CriticalChains
namespace Periodic.QuarticSites
open CriticalChains
noncomputable section
set_option maxHeartbeats 1100000
variable {r : ℝ}

def leftHeight (i : ℕ) := -a (6+i)
def rightHeight (r : ℝ) (i : ℕ) := b r (9+i)

theorem left_start : leftHeight 0 ≤ 0.201 := by norm_num [leftHeight,a,F]

theorem move {m : ℕ} {x y : ℝ} (hr : 0 < r) (h : b r m ≤ x)
    (hy : 0 ≤ y) (he : x ≤ F y) : b r (m+1) ≤ y := by
  obtain ⟨_,hp,hf⟩ := reverse_step hr m
  by_contra! hn
  unfold F at he hf
  linarith only [he,hf,h,hn,pow_le_pow_left₀ hy hn.le 2]

theorem right_start (hr : 0 < r) (hu : r ≤ 23/10) : rightHeight r 0 ≤ 0.253 := by
  have h0 : b r 0 ≤ 23/10 := hu
  have h1 : b r 1 ≤ 1.366432 := move hr h0 (by norm_num) (by norm_num [F])
  have h2 : b r 2 ≤ 0.932063 := move hr h1 (by norm_num) (by norm_num [F])
  have h3 : b r 3 ≤ 0.692373 := move hr h2 (by norm_num) (by norm_num [F])
  have h4 : b r 4 ≤ 0.544263 := move hr h3 (by norm_num) (by norm_num [F])
  have h5 : b r 5 ≤ 0.445174 := move hr h4 (by norm_num) (by norm_num [F])
  have h6 : b r 6 ≤ 0.3749 := move hr h5 (by norm_num) (by norm_num [F])
  have h7 : b r 7 ≤ 0.322801 := move hr h6 (by norm_num) (by norm_num [F])
  have h8 : b r 8 ≤ 0.282811 := move hr h7 (by norm_num) (by norm_num [F])
  exact move hr h8 (by norm_num) (by norm_num [F])

theorem right_second (hr : 0 < r) (hu : r ≤ 23/10) : rightHeight r 1 ≤ 0.228 :=
  move hr (right_start hr hu) (by norm_num) (by norm_num [F])

theorem left_pos (i : ℕ) : 0 < leftHeight i := neg_pos.mpr (left (6+i)).2
theorem right_pos (hr : 0 < r) (i : ℕ) : 0 < rightHeight r i :=
  (reverse_step hr (9+i)).1

theorem left_edge (i : ℕ) :
    leftHeight (i+1) = leftHeight i - (leftHeight i)^2/2 := by
  unfold leftHeight
  rw [← Nat.add_assoc,a,F]
  ring

theorem right_edge (hr : 0 < r) (i : ℕ) :
    rightHeight r i = rightHeight r (i+1) + (rightHeight r (i+1))^2/2 := by
  unfold rightHeight
  rw [← Nat.add_assoc]
  exact (reverse_step hr (9+i)).2.2.symm

theorem left_dec : Antitone leftHeight := by
  apply antitone_nat_of_succ_le
  intro i
  rw [left_edge]
  nlinarith

theorem right_dec (hr : 0 < r) : Antitone (rightHeight r) := by
  apply antitone_nat_of_succ_le
  intro i
  linarith only [right_edge hr i, sq_nonneg (rightHeight r (i+1))]

#print axioms left_start
#print axioms move
#print axioms right_start
#print axioms right_second
#print axioms left_pos
#print axioms right_pos
#print axioms left_edge
#print axioms right_edge
#print axioms left_dec
#print axioms right_dec
end
end Periodic.QuarticSites

