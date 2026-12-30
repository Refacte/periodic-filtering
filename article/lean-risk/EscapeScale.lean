import EscapeTable
namespace Periodic.EscapeScale
open Finset EscapeNewton EscapeMajor EscapeTable
noncomputable section
set_option maxHeartbeats 1000000
variable {M X V : ℤ} {x v : ℝ} {m : ℕ} {g : ℕ → ℤ}

/-- The product of two factors in the convolution at order i+1 is
    independent of the index r. -/
theorem pair (M a b : ℝ) {i r : ℕ} (hr : r ≤ i) :
    M*(2*M)^r*a * (M*(2*M)^(i-r)*b) = M^2*(2*M)^i*(a*b) := by
  calc
    _ = M^2*((2*M)^r*(2*M)^(i-r))*(a*b) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hr]

theorem rescale (hX : (X:ℝ) = M*x) (hV : (V:ℝ) = M*v) (i j : ℕ) :
    (integers X V M i j : ℝ) = M*(2*(M:ℝ))^i * (orbit v x j).coeff i := by
  induction j generalizing i with
  | zero =>
    cases i <;> simp [integers, states, orbit, hX]
  | succ j ih =>
    cases i with
    | zero =>
      rw [(integer_rows X V M).first, zero, hX]
      ring
    | succ i =>
      have hs : (∑ r ∈ range (i+1),
          (integers X V M r j : ℝ) * (integers X V M (i-r) j : ℝ)) =
          (M:ℝ)^2*(2*M)^i *
          (∑ r ∈ range (i+1), (orbit v x j).coeff r * (orbit v x j).coeff (i-r)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro r hr
        rw [ih, ih]
        exact pair _ _ _ (Nat.le_of_lt_succ (mem_range.mp hr))
      rw [(integer_rows X V M).step, mul_one, coefficient]
      push_cast
      rw [ih, hs]
      by_cases hi : i = 0
      · subst i
        simp only [if_true, hV]
        ring
      · simp only [hi, if_false]
        ring

theorem numerator_cast (hX : (X:ℝ) = M*x) (hV : (V:ℝ) = M*v) (m j : ℕ) :
    (numerator X V M m j : ℝ) = M*(2*(M:ℝ))^m * cut (orbit v x j) m := by
  unfold numerator weighted cut
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hm := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [rescale hX hV]
  calc
    _ = (M:ℝ)*((2*M)^i*(2*M)^(m-i))*(orbit v x j).coeff i := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hm]

theorem exact_numerator (hX : (X:ℝ) = M*x) (hV : (V:ℝ) = M*v)
    (hg : ∀ t ≤ m, g t = numerator X V M m t) (j : ℕ) :
    ((extrapolate m j g : ℤ) : ℝ) = M*(2*(M:ℝ))^m * cut (orbit v x j) m := by
  rw [integer_exact X V M hg, numerator_cast hX hV]

#print axioms pair
#print axioms rescale
#print axioms numerator_cast
#print axioms exact_numerator
end
end Periodic.EscapeScale

