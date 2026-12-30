import MatchedOrbit
import MatchedCell
import Mathlib.Algebra.BigOperators.Intervals
namespace Periodic.MatchedLimits
open CriticalChains MatchedOrbit MatchedCell Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {v r : ℝ} {s n : ℕ}

def R0 (u : ℝ) := CriticalLog.residual B u

def paired (r : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (R0 (a i) + R0 (b r (i+1)))

def full (r : ℝ) : ℝ := CriticalLog.phase r - (CriticalLog.D r + B r - B (-1))

theorem zero : R0 0 = 0 := by norm_num [R0, CriticalLog.residual, CriticalLog.E, F, B]

theorem telescope (hr : 0 < r) (n : ℕ) :
    paired r n = CriticalLog.center r B n - (CriticalLog.D r + B r - B (-1)) := by
  induction n with
  | zero =>
    have hd : CriticalLog.D (-1) = -2 := by norm_num [CriticalLog.D]
    simp only [paired, range_zero, sum_empty, CriticalLog.center, b, a, hd, Nat.cast_zero]
    ring
  | succ n ih =>
    unfold paired at ih ⊢
    rw [sum_range_succ, ih]
    unfold R0
    linarith only [CriticalLog.center_step hr B n]

theorem limit (hr : 0 < r) (hu : r ≤ 4) : Tendsto (paired r) atTop (𝓝 (full r)) := by
  have h := CriticalLog.center_limit hr hu (B_deriv 0).continuousAt
  exact (h.sub_const _).congr' (Eventually.of_forall fun n => (telescope hr n).symm)

theorem parts (v : ℝ) (s : ℕ) :
    (∑ i ∈ range s, (R0 (neg v i) + R0 (pos v s (i+1)))) =
      ∑ i ∈ range s, R0 (x v i) := by
  rw [sum_add_distrib]
  have he : (∑ i ∈ range s, R0 (pos v s (i+1))) =
      ∑ i ∈ range s, R0 (max (x v i) 0) := by
    apply Eq.trans _ (sum_range_reflect (fun i => R0 (max (x v i) 0)) s)
    apply sum_congr rfl
    intro i _
    unfold pos
    rw [show s-(i+1) = s-1-i by omega]
  rw [he, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold neg
  rcases le_total (x v i) 0 with h|h
  · rw [min_eq_left h, max_eq_right h, zero, add_zero]
  · rw [min_eq_right h, max_eq_left h, zero, zero_add]

/-- Both parts may be padded to an arbitrary common length. -/
theorem extend (hv : 0 ≤ v) (hs : 0 ≤ x v s) (hn : s ≤ n) :
    (∑ i ∈ range n, (R0 (neg v i) + R0 (pos v s (i+1)))) =
      ∑ i ∈ range s, R0 (x v i) := by
  rw [← parts]
  symm
  apply sum_subset (range_mono hn)
  intro i _ hi
  simp only [mem_range, not_lt] at hi
  rw [no_neg hv hs hi, no_pos v (show s ≤ i+1 by omega), zero, add_zero]

#print axioms zero
#print axioms telescope
#print axioms limit
#print axioms parts
#print axioms extend
end
end Periodic.MatchedLimits

