import Mathlib.Analysis.Complex.ExponentialBounds
namespace Periodic.PhaseLogRatio
noncomputable section
open Real Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

theorem two :
    693147180559945309416/10^21 < log 2 ∧ log 2 < 693147180559945309418/10^21 := by
  have h := abs_log_sub_add_sum_range_le (show |(1/2:ℝ)| < 1 by norm_num) 76
  rw [show (1:ℝ)-1/2 = 2⁻¹ by norm_num,log_inv] at h
  simp_rw [sum_range_succ] at h
  norm_num at h
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor <;> linarith

theorem half :
    405465108108164381977/10^21 < log (3/2) ∧ log (3/2) < 405465108108164381979/10^21 := by
  have h := abs_log_sub_add_sum_range_le (show |(1/3:ℝ)| < 1 by norm_num) 50
  rw [show (1:ℝ)-1/3 = (3/2)⁻¹ by norm_num,log_inv] at h
  simp_rw [sum_range_succ] at h
  norm_num at h
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor <;> linarith

theorem ratio :
    58496250072115618144/10^20 < log (3/2)/log 2 ∧
    log (3/2)/log 2 < 58496250072115618146/10^20 := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  obtain ⟨a,b⟩ := two
  obtain ⟨c,d⟩ := half
  constructor <;> linarith

#print axioms two
#print axioms half
#print axioms ratio
end
end Periodic.PhaseLogRatio
