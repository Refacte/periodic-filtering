import Shell
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Periodic.ShellBound
noncomputable section
open Shell

set_option maxHeartbeats 1600000

/-- An elementary upper bound for the logarithm of 2 without logarithms. -/
theorem two : 2 ≤ Real.exp (697/1000) := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 697/64000+1)
    (Real.add_one_le_exp (697/64000)) 64
  rw [← Real.exp_nat_mul] at h
  rw [show ((64:ℕ):ℝ) * (697/64000) = 697/1000 by norm_num] at h
  exact (by norm_num : (2:ℝ) ≤ (697/64000 + 1)^64).trans h

/-- The tangent estimate is valid to either side of 2^25.
The sufficient cutoff is slightly smaller than that dyadic value. -/
theorem decay {k : ℕ} (hk : 27300000 ≤ k) : (k:ℝ)^4 * factor (1/256) 257 ^ k ≤ 1 := by
  have hk' : (27300000:ℝ) ≤ k := by exact_mod_cast hk
  have hθ : factor (1/256) 257 ≤ Real.exp (-1/394753) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    norm_num [factor]
  have hp : (k:ℝ) ≤ Real.exp (25*(697/1000)+(k/2^25-1)) := by
    have v := pow_le_pow_left₀ (by norm_num) two 25
    rw [← Real.exp_nat_mul] at v
    norm_num at v
    rw [Real.exp_add]
    have h := Real.add_one_le_exp ((k:ℝ)/2^25-1)
    rw [sub_add_cancel] at h
    calc
      (k:ℝ) = 2^25 * ((k:ℝ)/2^25) := by ring
      _ ≤ _ := mul_le_mul (by norm_num; exact v) h (by positivity) (Real.exp_pos _).le
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hp 4)
    (pow_le_pow_left₀ (by unfold factor; positivity) hθ k)
    (by unfold factor; positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
  norm_num
  linarith only [hk']

#print axioms two
#print axioms decay
end
end Periodic.ShellBound
