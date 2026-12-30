import PoleGram
namespace Periodic.SlowSwitch
noncomputable section
set_option maxHeartbeats 2200000

theorem block : (0.998:ℝ)^500 < 1/2 := by
  have b : 2 < (1+1/499:ℝ)^500 := by
    apply lt_of_lt_of_le _ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/499) 500)
    norm_num
  have h := mul_lt_mul_of_pos_right b (show (0:ℝ) < 0.998^500 by positivity)
  rw [← mul_pow,show (1+1/499:ℝ)*0.998=1 by norm_num,one_pow] at h
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  exact h

/-- The terminal geometric step and the fast-density step both
    fit inside the dyadic energy budget. -/
theorem powers (a : ℕ) :
    (0.998:ℝ)^(500*(3*a+13)) < (1/2:ℝ)^(3*a+12) ∧
    (4/5:ℝ)^(5*(3*a+13)) < (1/2:ℝ)^(3*a+12) := by
  have s : (1/2:ℝ)^(3*a+13) < (1/2:ℝ)^(3*a+12) := by
    rw [show 3*a+13=3*a+12+1 by omega,pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  constructor
  · rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) block.le _).trans_lt s
  · rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (by norm_num : (4/5:ℝ)^5 ≤ 1/2) _).trans_lt s

/-- i denotes k+1, N denotes n-1. -/
theorem dichotomy (p : ℕ → ℝ) (mono : Antitone p) (i N J : ℕ)
    (pos : 0 < p i) (room : i+J ≤ N) {s : ℝ} (fit : (0.998:ℝ)^J < s) :
    p N ≤ s*p i ∨ ∃ j, i ≤ j ∧ j < i+J ∧ 0.998*p j ≤ p (j+1) := by
  by_cases slow : ∃ j, i ≤ j ∧ j < i+J ∧ 0.998*p j ≤ p (j+1)
  · exact Or.inr slow
  push Not at slow
  have walk (j : ℕ) (hj : j ≤ J) : p (i+j) ≤ 0.998^j*p i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,pow_succ',mul_assoc]
      exact (slow (i+j) (by omega) (by omega)).le.trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))
  exact Or.inl ((mono room).trans ((walk J le_rfl).trans
    (mul_le_mul_of_nonneg_right fit.le pos.le)))

#print axioms block
#print axioms powers
#print axioms dichotomy
end
end Periodic.SlowSwitch
