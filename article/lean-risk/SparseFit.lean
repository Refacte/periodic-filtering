import SparseKernel
import SoftArc
import SoftCorner

namespace Periodic.SparseFit
noncomputable section
open SparseKernel Physical MomentLens SparseGap
set_option maxHeartbeats 2400000

theorem realize_all {n : ℕ} {p q : Physical.Seq}
    (lens : ∀ i ≤ n, feasible (p i) (q i)) :
    ∃ l r : Physical.Seq, ∀ i ≤ n, arc (p i) (q i) (l i) (r i) := by
  have t (i : ℕ) : ∃ a b, i ≤ n → arc (p i) (q i) a b := by
    by_cases h : i ≤ n
    · obtain ⟨a,b,z⟩ := realize (lens i h)
      exact ⟨a,b,fun _ => z⟩
    exact ⟨0,0,fun k => False.elim (h k)⟩
  choose l r h using t
  exact ⟨l,r,h⟩

/-- The same certificate bounds the dual gap at an unknown minimizing
    path x. Its cell losses therefore control dual price errors. -/
theorem comparison {n : ℕ} {M W A B D base x y opt cost : Physical.Seq} {c : ℝ}
    (a : D 0 = 0) (b : D (n+1) = 0)
    (balance : ∀ i < n, B i + A (i+1) = 2*D (i+1)-D i-D (i+2))
    (start : x 0 = y 0 ∨ A 0+D 1+c = 0)
    (last : x (n+1) = y (n+1))
    (minimizer : value n M W x opt c ≤ value n M W y cost c) :
    gap n M W A B D base x opt ≤ gap n M W A B D base y cost := by
  rw [← SparseGap.identity M W base y cost c a b balance,
      ← SparseGap.identity M W base x opt c a b balance]
  apply sub_le_sub minimizer
  unfold SparseGap.bound
  rcases start with e|e
  · rw [e,last]
  rw [e,zero_mul,zero_mul,last]

theorem price {d u A B a b E P : ℝ} (pp : 0 < P) (x : 0 ≤ a) (y : 0 ≤ b)
    (ac : P*a^3 ≤ 16*A) (bc : P*b^3 ≤ 16*B) (cash : A+B ≤ E)
    (error : |d-u| ≤ a+b) : P*|d-u|^3 ≤ 64*E := by
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) error 3) pp.le).trans
    (SoftCorner.primal pp x y ac bc cash)

theorem refine_width {w g a e P A : ℝ} (pp : 0 < P) (ee : 0 ≤ e) (hit : g ≤ w+a)
    (lower : P*a^3 ≤ 16*A) (budget : 16*A ≤ P*e^3)
    (clip : P*w*a^2 ≤ 16*A) : P*(g-e)*a^2 ≤ 16*A := by
  have z : a ≤ e := by
    by_contra! h
    exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h ee (by decide : (3:ℕ) ≠ 0)) pp).not_ge
      (lower.trans budget)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show g-e ≤ w by linarith only [hit,z]) pp.le) (sq_nonneg a)).trans clip

#print axioms realize_all
#print axioms comparison
#print axioms price
#print axioms refine_width
end
end Periodic.SparseFit
