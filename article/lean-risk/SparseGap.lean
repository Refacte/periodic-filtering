import LogScale

namespace Periodic.SparseGap
noncomputable section
open Finset
set_option maxHeartbeats 2600000

abbrev Seq := ℕ → ℝ

def tap (M y : Seq) (i : ℕ) := M (i+1)+2*y (i+1)-y i-y (i+2)
def charge (w t : ℝ) := w * max (-t) 0
def value (n : ℕ) (M W y cost : Seq) (c : ℝ) :=
  (∑ j ∈ range (n+1), cost j) + c*y 0 + ∑ i ∈ range n, charge (W i) (tap M y i)
def bound (n : ℕ) (M A B D base y : Seq) (c : ℝ) :=
  (∑ j ∈ range (n+1), base j) - (∑ i ∈ range n, D (i+1)*M (i+1))
    + (A 0+D 1+c)*y 0+(B n+D n)*y (n+1)
def gap (n : ℕ) (M W A B D base y cost : Seq) :=
  (∑ j ∈ range (n+1), (cost j-(base j + A j*y j + B j*y (j+1)))) +
  ∑ i ∈ range n, (charge (W i) (tap M y i) + D (i+1)*tap M y i)

variable {n : ℕ} {M W A B D base x y cost opt : Seq} {c : ℝ}

/-- One pass, n+1 cells, n interior rows. Interior multipliers occupy
    D 1 through D n. Endpoints are fixed or have a zero boundary coefficient. -/
theorem telescope (y : Seq) (a : D 0 = 0) (b : D (n+1) = 0)
    (balance : ∀ i < n, B i + A (i+1) = 2*D (i+1)-D i-D (i+2)) :
    (∑ j ∈ range (n+1), (A j*y j + B j*y (j+1))) =
     (A 0+D 1)*y 0 + (B n+D n)*y (n+1) +
       ∑ i ∈ range n, D (i+1)*(2*y (i+1)-y i-y (i+2)) := by
  have h (m : ℕ) (hm : m ≤ n) :
      (∑ j ∈ range (m+1), (A j*y j + B j*y (j+1))) =
      (A 0+D 1)*y 0 + (B m+D m)*y (m+1) - D (m+1)*y m +
        ∑ i ∈ range m, D (i+1)*(2*y (i+1)-y i-y (i+2)) := by
    induction m with
    | zero => simp [a]; ring
    | succ i ih =>
      rw [sum_range_succ _ (i.succ),ih (by omega),sum_range_succ _ i]
      linarith only [congrArg (fun u : ℝ => u*y (i+1)) (balance i hm)]
  simpa only [b,zero_mul,sub_zero] using h n le_rfl

theorem identity (M W base y cost : Seq) (c : ℝ)
    (a : D 0 = 0) (b : D (n+1) = 0)
    (balance : ∀ i < n, B i + A (i+1) = 2*D (i+1)-D i-D (i+2)) :
    value n M W y cost c - bound n M A B D base y c = gap n M W A B D base y cost := by
  have split (i : ℕ) : D (i+1)*tap M y i =
      D (i+1)*M (i+1)+D (i+1)*(2*y (i+1)-y i-y (i+2)) := by unfold tap; ring
  have s := telescope y a b balance
  unfold value bound gap
  simp only [split,sum_sub_distrib,sum_add_distrib] at s ⊢
  linarith only [s]

theorem hinge {d w t : ℝ} (u : 0 ≤ d) (v : d ≤ w) :
    0 ≤ charge w t + d*t := by
  unfold charge
  rcases le_total 0 t with h|h
  · rw [max_eq_right (neg_nonpos.mpr h),mul_zero,zero_add]
    exact mul_nonneg u h
  · rw [max_eq_left (neg_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonpos_right v h]

theorem weak (c : ℝ) (a : D 0 = 0) (b : D (n+1) = 0)
    (balance : ∀ i < n, B i + A (i+1) = 2*D (i+1)-D i-D (i+2))
    (box : ∀ i < n, 0 ≤ D (i+1) ∧ D (i+1) ≤ W i)
    (cell : ∀ j ≤ n, base j + A j*y j + B j*y (j+1) ≤ cost j) :
    bound n M A B D base y c ≤ value n M W y cost c := by
  apply sub_nonneg.mp
  rw [identity M W base y cost c a b balance]
  apply add_nonneg
  · apply sum_nonneg
    exact fun i h => sub_nonneg.mpr (cell i (Nat.le_of_lt_succ (mem_range.mp h)))
  · apply sum_nonneg
    intro i h
    obtain ⟨u,v⟩ := box i (mem_range.mp h)
    exact hinge u v

/-- Trial cost above any feasible comparison cost (including the exact
    minimum) is bounded by nonnegative local terms, without cancellation. -/
theorem certify (a : D 0 = 0) (b : D (n+1) = 0)
    (balance : ∀ i < n, B i + A (i+1) = 2*D (i+1)-D i-D (i+2))
    (box : ∀ i < n, 0 ≤ D (i+1) ∧ D (i+1) ≤ W i)
    (cell : ∀ j ≤ n, base j + A j*x j + B j*x (j+1) ≤ opt j)
    (start : x 0 = y 0 ∨ A 0+D 1+c = 0)
    (last : x (n+1) = y (n+1)) :
    value n M W y cost c - value n M W x opt c ≤ gap n M W A B D base y cost := by
  rw [← identity M W base y cost c a b balance]
  apply sub_le_sub_left
  have z := weak (M:=M) c a b balance box cell
  unfold bound at z ⊢
  rcases start with v|v
  · rw [← v,← last]
    exact z
  · rw [v,last,zero_mul] at z
    rw [v,zero_mul]
    exact z

#print axioms telescope
#print axioms identity
#print axioms hinge
#print axioms weak
#print axioms certify
end
end Periodic.SparseGap
