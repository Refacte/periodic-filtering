import CriticalChains
namespace Periodic.MatchedOrbit
open CriticalChains
noncomputable section
set_option maxHeartbeats 1000000
variable {u v w : ℝ} {s : ℕ}

def x (v : ℝ) (i : ℕ) : ℝ := EscapeOrbit.yval v i - 1

def neg (v : ℝ) (i : ℕ) : ℝ := min (x v i) 0

/-- The nonnegative part in reverse order. Natural subtraction
    automatically continues it by zero beyond the physical chain. -/
def pos (v : ℝ) (s i : ℕ) : ℝ := max (x v (s-i)) 0

theorem init (v : ℝ) : x v 0 = -1 := by simp [x, EscapeOrbit.yval]

theorem step (v : ℝ) (i : ℕ) : x v (i+1) = x v i + ((x v i)^2+v)/2 := by
  unfold x
  rw [EscapeOrbit.yval, EscapeOrbit.f]
  ring

theorem move (v : ℝ) (i : ℕ) : x v (i+1) = F (x v i) + v/2 := by
  rw [step, F]
  ring

theorem floor (hv : 0 ≤ v) (i : ℕ) : -1 ≤ x v i := by
  unfold x
  linarith [(EscapeOrbit.positive hv i).1]

theorem monotone (hv : 0 ≤ v) : Monotone (x v) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [step]
  exact le_add_of_nonneg_right (by positivity)

theorem left_cell (hu : -1 ≤ u) (h : u ≤ w) (hw : w ≤ 0) :
    F u ≤ F w ∧ F w - F u ≤ w-u := by
  have hp : 0 ≤ w-u := by linarith
  unfold F
  constructor
  · nlinarith [mul_nonneg hp (show 0 ≤ 2+u+w by linarith)]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hp (show u+w ≤ 0 by linarith)]

theorem neg_cell (hv : 0 ≤ v) (i : ℕ) :
    F (neg v i) ≤ neg v (i+1) ∧ neg v (i+1) ≤ F (neg v i) + v/2 := by
  unfold neg
  rw [move]
  rcases le_total (x v i) 0 with h|h
  · have h1 := (left_cell (floor hv i) h le_rfl).1
    have h0 : F 0 = 0 := by norm_num [F]
    rw [min_eq_left h]
    exact ⟨le_min (by linarith) (h1.trans h0.le), min_le_left _ _⟩
  · have h1 : 0 ≤ F (x v i) + v/2 := by unfold F; positivity
    rw [min_eq_right h, min_eq_right h1]
    norm_num [F]
    positivity

theorem pos_cell (hv : 0 ≤ v) (s i : ℕ) :
    F (pos v s (i+1)) ≤ pos v s i ∧ pos v s i ≤ F (pos v s (i+1)) + v/2 := by
  unfold pos
  by_cases h : i < s
  · let j := s-(i+1)
    rw [show s-i = j+1 by unfold j; omega, move]
    rcases le_total (x v j) 0 with h1|h1
    · have he := (left_cell (floor hv j) h1 le_rfl).1
      rw [max_eq_right h1]
      have h0 : F 0 = 0 := by norm_num [F]
      exact ⟨h0.le.trans (le_max_right _ _), max_le (by linarith) (by linarith)⟩
    · have he : 0 ≤ F (x v j) + v/2 := by unfold F; positivity
      rw [max_eq_left h1, max_eq_left he]
      exact ⟨by linarith, le_rfl⟩
  · rw [show s-i = 0 by omega, show s-(i+1) = 0 by omega, init]
    norm_num [F]
    positivity

theorem no_neg (hv : 0 ≤ v) (hs : 0 ≤ x v s) {i : ℕ} (hi : s ≤ i) : neg v i = 0 :=
  min_eq_right (hs.trans (monotone hv hi))

theorem no_pos (v : ℝ) {i : ℕ} (hi : s ≤ i) : pos v s i = 0 := by
  unfold pos
  rw [Nat.sub_eq_zero_of_le hi, init]
  norm_num

#print axioms init
#print axioms step
#print axioms move
#print axioms floor
#print axioms monotone
#print axioms left_cell
#print axioms neg_cell
#print axioms pos_cell
#print axioms no_neg
#print axioms no_pos
end
end Periodic.MatchedOrbit

