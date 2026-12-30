import EscapeDegree
namespace Periodic.EscapeNewton
open Finset fwdDiff EscapeDegree
noncomputable section
set_option maxHeartbeats 1000000
variable {R : Type*} [CommRing R] {f g : ℕ → R} {m n : ℕ}

/-- A coefficient array indexed by order and then time. The parameters
    (v, a) are (v, 1/2) in (8) and (VM, 1) in the integer recurrence. -/
structure Rows (C : ℕ → ℕ → R) (x v a : R) : Prop where
  first : ∀ j, C 0 j = x
  step : ∀ i j, C (i+1) (j+1) = C (i+1) j +
    ((∑ r ∈ range (i+1), C r j * C (i-r) j) + (if i = 0 then v else 0)) * a

variable {C : ℕ → ℕ → R} {x v a : R}

theorem degree (h : Rows C x v a) (i : ℕ) : Deg (C i) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero =>
      rw [show C 0 = fun _ => x from funext h.first]
      exact constant x 0
    | succ i =>
      apply EscapeDegree.next
      have he : Δ_[1] (C (i+1)) = fun j =>
          ((∑ r ∈ range (i+1), C r j * C (i-r) j) + (if i = 0 then v else 0)) * a := by
        funext j
        rw [fwdDiff, h.step]
        exact add_sub_cancel_left _ _
      rw [he]
      apply scale
      refine EscapeDegree.add ?_ (constant _ i)
      refine EscapeDegree.sum (range (i+1)) (fun r => C r * C (i-r)) ?_
      intro r hr
      have hri := mem_range.mp hr
      have hp := product (ih r hri) (ih (i-r) (by omega))
      rw [Nat.add_sub_of_le (by omega : r ≤ i)] at hp
      exact hp

def extrapolate (m j : ℕ) (A : ℕ → R) : R :=
  ∑ i ∈ range (m+1), (j.choose i : R) * Δ_[1]^[i] A 0

/-- Gregory-Newton with the degree cutoff independent of the target j.
    Both interpolation and extrapolation are included. -/
theorem exact_value (hf : Deg f m) (j : ℕ) : extrapolate m j f = f j := by
  have hj : extrapolate j j f = f j := by
    simpa [extrapolate, nsmul_eq_mul] using (shift_eq_sum_fwdDiff_iter 1 f j 0).symm
  refine Eq.trans ?_ hj
  unfold extrapolate
  rcases le_total m j with h | h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro i _ hi
    have hmi : m < i := by simp at hi; omega
    rw [tail hf hmi]
    simp
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro i _ hi
    have hji : j < i := by simp at hi; omega
    simp [Nat.choose_eq_zero_of_lt hji]

/-- Only the table at indices 0 through m matters. -/
theorem table (h : ∀ t ≤ m, g t = f t) (j : ℕ) :
    extrapolate m j g = extrapolate m j f := by
  apply sum_congr rfl
  intro i hi
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hi' := mem_range.mp hi
  have ht' := mem_range.mp ht
  simp [h t (by omega)]

theorem from_table (hf : Deg f m) (h : ∀ t ≤ m, g t = f t) (j : ℕ) :
    extrapolate m j g = f j := (table h j).trans (exact_value hf j)

def weighted (C : ℕ → ℕ → R) (w : ℕ → R) (m j : ℕ) : R :=
  ∑ i ∈ range (m+1), C i j * w i

theorem weighted_degree (h : Rows C x v a) (w : ℕ → R) (m : ℕ) :
    Deg (weighted C w m) m := by
  refine EscapeDegree.sum (range (m+1)) (fun i j => C i j * w i) ?_
  intro i hi
  exact scale (raise (degree h i) (Nat.le_of_lt_succ (mem_range.mp hi))) (w i)

theorem weighted_exact (h : Rows C x v a) (w : ℕ → R)
    (hg : ∀ t ≤ m, g t = weighted C w m t) (j : ℕ) :
    extrapolate m j g = weighted C w m j :=
  from_table (weighted_degree h w m) hg j

/-- The binomial update with integer division remains exact even at
    and beyond the target time. -/
theorem choose_step (j i : ℕ) : j.choose i * (j-i) / (i+1) = j.choose (i+1) := by
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i)]

#print axioms degree
#print axioms exact_value
#print axioms table
#print axioms from_table
#print axioms weighted_degree
#print axioms weighted_exact
#print axioms choose_step
end
end Periodic.EscapeNewton

