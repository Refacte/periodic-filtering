import CriticalDegree
namespace Periodic.CriticalRadius
open CriticalDegree Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {p : ℕ → ℝ} {m i : ℕ}

theorem radius_factor (hi : i ≤ m) : ((i+1).factorial:ℝ) ≤ (m+1:ℝ)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    apply mul_le_mul _ (ih (by omega)) (by positivity) (by positivity)
    exact_mod_cast Nat.succ_le_succ hi

theorem coefficient (hp : Recurrence p m) (hm : 1 ≤ m) (hi : i ≤ m) :
    |p i| ≤ (m:ℝ)^i / (2*m) := by
  have h : (0:ℝ) < m := by positivity
  cases i with
  | zero => rw [hp.zero, abs_zero]; positivity
  | succ i =>
    have hf : ((i+1).factorial:ℝ) ≤ (m:ℝ)^i := by
      cases m with
      | zero => omega
      | succ m =>
        rw [Nat.cast_succ]
        exact radius_factor (by omega)
    apply (factorial hp hi).trans
    rw [pow_succ]
    field_simp
    exact hf

theorem geometric (n : ℕ) : (∑ j ∈ range n, (1/2:ℝ)^(j+1)) ≤ 1 := by
  have he : (∑ j ∈ range n, (1/2:ℝ)^(j+1)) + (1/2:ℝ)^n = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      linarith
  linarith [pow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) n]

theorem binomial (hi : i ≤ m) (j : ℕ) :
    (i.choose j : ℝ) ≤ (m:ℝ)^j := by
  exact_mod_cast (Nat.choose_le_pow i j).trans (Nat.pow_le_pow_left hi j)

#print axioms radius_factor
#print axioms coefficient
#print axioms geometric
#print axioms binomial
end
end Periodic.CriticalRadius

