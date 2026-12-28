import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace Filter118.Transpose

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

-- The output row can have a vector target, e.g. two neighboring coefficients.
def row (U : ℕ → E →ₗ[ℝ] E) (L : E →ₗ[ℝ] F) : ℕ → E →ₗ[ℝ] F
  | 0 => L
  | i+1 => (row U L i).comp (U i)

variable (U : ℕ → E →ₗ[ℝ] E) (L : E →ₗ[ℝ] F)

theorem step (i : ℕ) (v : E) : row U L (i+1) v = row U L i (U i v) := by
  rw [row, LinearMap.comp_apply]

-- The boundary condition at n remains free, including n = 0.
theorem expansion (x z : ℕ → E) (n : ℕ)
    (h : ∀ i < n, x i = z i + U i (x (i+1))) :
    L (x 0) = (∑ i ∈ Finset.range n, row U L i (z i)) + row U L n (x n) := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    have prev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [prev, Finset.sum_range_succ, h n (Nat.lt_succ_self n), map_add, step, add_assoc]

-- Local defects can include the error of an arbitrary proposed trajectory y.
theorem discrepancy (x y z : ℕ → E) (n : ℕ)
    (h : ∀ i < n, x i - y i = z i + U i (x (i+1) - y (i+1)))
    (b c : F) :
    (b + L (x 0)) - (c + L (y 0)) =
      (b - c) + (∑ i ∈ Finset.range n, row U L i (z i)) +
        row U L n (x n - y n) := by
  have he := expansion U L (fun i => x i - y i) z n h
  rw [map_sub] at he
  rw [add_assoc (b - c), ← he]
  abel

-- The individual allowances are for the actual projected perturbations.
theorem enclosure (x y z : ℕ → E) (n : ℕ)
    (h : ∀ i < n, x i - y i = z i + U i (x (i+1) - y (i+1)))
    (b c : F) (d : ℕ → ℝ) (p q : ℝ)
    (hb : ‖b - c‖ ≤ p) (ht : ‖row U L n (x n - y n)‖ ≤ q)
    (hf : ∀ i < n, ‖row U L i (z i)‖ ≤ d i) :
    ‖(b + L (x 0)) - (c + L (y 0))‖ ≤
        p + (∑ i ∈ Finset.range n, d i) + q := by
  rw [discrepancy U L x y z n h b c]
  apply (norm_add_le _ _).trans
  apply add_le_add _ ht
  apply (norm_add_le _ _).trans
  apply add_le_add hb
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hf i (Finset.mem_range.mp hi))

#print axioms step
#print axioms expansion
#print axioms discrepancy
#print axioms enclosure
end Filter118.Transpose

