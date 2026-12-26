import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter94.Hankel94
open Finset
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι]

def sq (x : ι → ℝ) : ℝ := ∑ i, (x i)^2
def fro (A : ι → ι → ℝ) : ℝ := ∑ i, sq (A i)
def act (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ := ∑ j, A i j * x j

theorem nonneg (A : ι → ι → ℝ) : 0 ≤ fro A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem froBound (A : ι → ι → ℝ) (x : ι → ℝ) :
    sq (act A x) ≤ fro A * sq x := by
  unfold fro
  rw [sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (A i) x

theorem nonsingular {M V E : ι → ι → ℝ}
    (hinv : ∀ x, act V (act M x) = x) (ht : fro V * fro E < 1)
    (x : ι → ℝ) (hx : 0 < sq x) (he : act M x = act E x) : False := by
  have h := froBound V (act M x)
  rw [hinv, he] at h
  have k := h.trans (mul_le_mul_of_nonneg_left (froBound E x) (nonneg V))
  rw [← mul_assoc] at k
  exact (not_lt_of_ge k) (by simpa using mul_lt_mul_of_pos_right ht hx)

theorem inflate (a b : ℝ) :
    (a+b)^2 ≤ (11/10)*a^2 + 11*b^2 := by
  nlinarith [sq_nonneg (a-10*b)]

theorem upperError (A B : ι → ι → ℝ) :
    fro (fun i j => A i j + B i j) ≤ (11/10)*fro A + 11*fro B := by
  unfold fro sq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun j _ => inflate (A i j) (B i j)

theorem shiftKernel (p y : ℕ → ℝ) (u : ℝ) (d i : ℕ) (hu : u ≠ 0)
    (h : ∑ j ∈ range (d+1), y (i+j) * p j = 0) :
    ∑ j ∈ range (d+1), u^(i+j)*y (i+j)*(p j/u^j) = 0 := by
  calc
    _ = u^i * ∑ j ∈ range (d+1), y (i+j)*p j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [pow_add]
      field_simp
    _ = 0 := by rw [h, mul_zero]

theorem multiplicity (x : ℕ → ℝ) (d : ℕ) :
    (∑ i ∈ range (d+1), ∑ j ∈ range (d+1), x (i+j)^2) ≤
     ((d+1 : ℕ) : ℝ) * ∑ k ∈ range (2*d+1), x k^2 := by
  have t (i : ℕ) (hi : i ∈ range (d+1)) :
      (∑ j ∈ range (d+1), x (i+j)^2) ≤ ∑ k ∈ range (2*d+1), x k^2 := by
    rw [← sum_image (f := fun k => x k^2) (g := fun j => i+j)
      (by intro a _ b _ h; exact Nat.add_left_cancel h)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      simp only [mem_range] at hi hj ⊢
      omega
    · exact fun _ _ _ => sq_nonneg _
  simpa using sum_le_sum t

#print axioms nonneg
#print axioms froBound
#print axioms nonsingular
#print axioms inflate
#print axioms upperError
#print axioms shiftKernel
#print axioms multiplicity

end Filter94.Hankel94
end
