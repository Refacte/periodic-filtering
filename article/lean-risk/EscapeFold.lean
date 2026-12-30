import EscapeTable
import Mathlib.Algebra.BigOperators.Intervals
namespace Periodic.EscapeFold
open Finset EscapeTable EscapeNewton
noncomputable section
set_option maxHeartbeats 1000000

/-- The upper part of the convolution is the lower part in reverse order. -/
theorem reflected (C : ℕ → ℤ) {n q : ℕ} (hq : q ≤ n+1) :
    (∑ r ∈ range q, C (n+1-q+r) * C (n-(n+1-q+r))) =
      ∑ r ∈ range q, C r * C (n-r) := by
  refine Eq.trans ?_ (sum_range_reflect (fun r => C r * C (n-r)) q)
  apply sum_congr rfl
  intro r hr
  have := mem_range.mp hr
  rw [show n-(n+1-q+r) = q-1-r by omega, show n-(q-1-r) = n+1-q+r by omega,
    mul_comm]

/-- At order n+1 the half sum is doubled. A diagonal square remains
    exactly when n+1 is odd. -/
def folded (C : ℕ → ℤ) (n : ℕ) : ℤ :=
  2 * (∑ r ∈ range ((n+1)/2), C r * C (n-r)) +
    if (n+1)%2 = 1 then C ((n+1)/2)^2 else 0

theorem convolution (C : ℕ → ℤ) (n : ℕ) :
    folded C n = ∑ r ∈ range (n+1), C r * C (n-r) := by
  let q := (n+1)/2
  have hq : q ≤ n+1 := by unfold q; omega
  have he : (∑ r ∈ range (n+1), C r * C (n-r)) =
      (∑ r ∈ range (n+1-q), C r * C (n-r)) + ∑ r ∈ range q, C r * C (n-r) := by
    rw [← reflected C hq, ← sum_range_add, Nat.sub_add_cancel hq]
  rw [he]
  unfold folded
  by_cases h : (n+1)%2 = 1
  · have h1 : n+1-q = q+1 := by unfold q; omega
    have h2 : n-q = q := by unfold q; omega
    rw [if_pos h, h1, sum_range_succ, h2]
    unfold q
    ring
  · have h1 : n+1-q = q := by unfold q; omega
    rw [if_neg h, h1]
    unfold q
    ring

def horner (c : ℕ → ℤ) (B : ℤ) : ℕ → ℤ
  | 0 => c 0
  | m+1 => horner c B m * B + c (m+1)

theorem horner_exact (c : ℕ → ℤ) (B : ℤ) (m : ℕ) :
    horner c B m = ∑ i ∈ range (m+1), c i * B^(m-i) := by
  induction m with
  | zero => simp [horner]
  | succ m ih =>
    rw [horner, ih, sum_mul, sum_range_succ _ (m+1), Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show m+1-i = m-i+1 by omega, pow_succ, mul_assoc]

theorem packed (X V M : ℤ) (j m : ℕ) :
    horner (states X V M j) (2*M) m = numerator X V M m j :=
  horner_exact _ _ _

theorem update (X V M : ℤ) (j n : ℕ) :
    states X V M (j+1) (n+1) = states X V M j (n+1) + folded (states X V M j) n +
      (if n = 0 then V*M else 0) := by
  rw [states, convolution]
  exact (add_assoc _ _ _).symm

#print axioms reflected
#print axioms convolution
#print axioms horner_exact
#print axioms packed
#print axioms update
end
end Periodic.EscapeFold

