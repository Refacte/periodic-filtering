import RoundMatrix
import RoundStep
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Periodic.RoundGrid
noncomputable section
open Real RoundMatrix
set_option maxHeartbeats 2300000

/-- The denominator exponent selected by integer arithmetic suffices. -/
theorem ceiling (n k : ℕ) (hn : 0 < n) :
    k ≤ ((k+n-1)/n)*n := by
  have m := Nat.mod_lt (k+n-1) hn
  have u := Nat.mod_add_div (k+n-1) n
  rw [Nat.mul_comm _ n]
  omega

theorem expBound {n : ℕ} (hn : 0 < n) :
    (1+1/(n:ℝ))^n ≤ 4 := by
  have nd : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : 1+1/(n:ℝ) ≤ exp (1/n) := by linarith only [add_one_le_exp (1/(n:ℝ))]
  calc
    _ ≤ exp (1/(n:ℝ))^n := pow_le_pow_left₀ (by positivity) h n
    _ = exp 1 := by rw [← exp_nat_mul]; congr 1; field_simp
    _ ≤ 4 := by linarith only [exp_one_lt_three]

theorem bound (n k : ℕ) (hn : 0 < n) :
    (1+1/(n:ℝ))^k ≤ (4:ℝ)^((k+n-1)/n) := by
  let m := (k+n-1)/n
  calc
    _ ≤ (1+1/(n:ℝ))^(m*n) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (ceiling n k hn)
    _ = ((1+1/(n:ℝ))^n)^m := by rw [Nat.mul_comm, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (expBound hn) m

/-- The ideal eigenvalue floor after k axis factors, and the
corresponding relative bound for the compensated matrix. -/
theorem finalMetric {n : ℕ} (hn : 0 < n) (k : ℕ)
    (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (low : ((n:ℝ)/(n+1))^k * (∑ i, x i^2) ≤ form A x) :
    let h := 1/((4:ℝ)^((k+n-1)/n) * (16*(n:ℝ)^3))
    form A x ≤ form (adjusted h A) x ∧
    form (adjusted h A) x ≤ (1+1/(8*(n:ℝ)^2))*form A x := by
  have nd : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : (n:ℝ)/(n+1) = (1+1/(n:ℝ))⁻¹ := by field_simp
  rw [h,inv_pow] at low
  dsimp only
  apply relative A x (by positivity) hn
  apply le_trans _ low
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← one_div]
  have p := one_div_le_one_div_of_le (by positivity) (bound n k hn)
  exact le_trans (le_of_eq (by field_simp)) p

#print axioms ceiling
#print axioms expBound
#print axioms bound
#print axioms finalMetric
end
end Periodic.RoundGrid
