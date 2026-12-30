import EscapeNewton
import EscapeMajor
namespace Periodic.EscapeTable
open Finset EscapeDegree EscapeNewton EscapeMajor
noncomputable section
set_option maxHeartbeats 1000000

def coef (v x : ℝ) (i j : ℕ) : ℝ := (orbit v x j).coeff i

theorem real_rows (v x : ℝ) : Rows (coef v x) x v (1/2) := by
  refine ⟨zero v x, ?_⟩
  intro i j
  unfold coef
  rw [coefficient]
  ring

theorem real_degree (v x : ℝ) (i : ℕ) : Deg (fun j => (orbit v x j).coeff i) i :=
  degree (real_rows v x) i

theorem cut_degree (v x : ℝ) (m : ℕ) : Deg (fun j => cut (orbit v x j) m) m := by
  refine EscapeDegree.sum (range (m+1)) (coef v x) ?_
  intro i hi
  exact raise (real_degree v x i) (Nat.le_of_lt_succ (mem_range.mp hi))

theorem cut_exact (v x : ℝ) {m : ℕ} {g : ℕ → ℝ}
    (hg : ∀ t ≤ m, g t = cut (orbit v x t) m) (j : ℕ) :
    extrapolate m j g = cut (orbit v x j) m :=
  from_table (cut_degree v x m) hg j

/-- One complete row at time j, before any truncation.
    Only indices up to i are read to advance index i. -/
def states (X V M : ℤ) : ℕ → ℕ → ℤ
  | 0 => fun i => if i = 0 then X else 0
  | j+1 => fun
    | 0 => X
    | i+1 => states X V M j (i+1) +
        ((∑ r ∈ range (i+1), states X V M j r * states X V M j (i-r)) +
          (if i = 0 then V*M else 0))

def integers (X V M : ℤ) (i j : ℕ) : ℤ := states X V M j i

theorem integer_rows (X V M : ℤ) : Rows (integers X V M) X (V*M) 1 := by
  constructor
  · intro j
    cases j <;> simp [integers, states]
  · intro i j
    simp [integers, states]

def numerator (X V M : ℤ) (m : ℕ) : ℕ → ℤ :=
  weighted (integers X V M) (fun i => (2*M)^(m-i)) m

theorem integer_degree (X V M : ℤ) (m : ℕ) : Deg (numerator X V M m) m :=
  weighted_degree (integer_rows X V M) (fun i => (2*M)^(m-i)) m

theorem integer_exact (X V M : ℤ) {m : ℕ} {g : ℕ → ℤ}
    (hg : ∀ t ≤ m, g t = numerator X V M m t) (j : ℕ) :
    extrapolate m j g = numerator X V M m j :=
  from_table (integer_degree X V M m) hg j

#print axioms real_rows
#print axioms real_degree
#print axioms cut_degree
#print axioms cut_exact
#print axioms integer_rows
#print axioms integer_degree
#print axioms integer_exact
end
end Periodic.EscapeTable

