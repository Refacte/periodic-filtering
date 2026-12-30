import PoleUnit
import PoleMixture
namespace Periodic.PoleAmplitude
noncomputable section
open PoleUnit PoleSchedule PoleSeries PolePower MeasureTheory Real Finset
set_option maxHeartbeats 2800000
variable {s u : ℝ}

theorem slow (hu : -0.01 ≤ u) (hv : u ≤ 0) : 0.99 ≤ (2:ℝ)^u ∧ (2:ℝ)^u ≤ 1 := by
  constructor
  · rw [Real.rpow_def_of_pos (by norm_num)]
    have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have b := Real.add_one_le_exp (Real.log 2*u)
    linarith only [b,hu,mul_le_mul_of_nonpos_right a hv]
  · simpa only [rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hv

theorem base (hl : 0 ≤ s) (hs : s ≤ 0.01) : 0.49 < w s ∧ w s ≤ 1/2 := by
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      0.99 ≤ (2:ℝ)^(-s*t) ∧ (2:ℝ)^(-s*t) ≤ 1 := by
    apply slow
    · linarith only [hs,mul_le_mul_of_nonneg_left ht.2 hl]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hl]) ht.1
  have b : (∫ t in (0:ℝ)..1, t*(0.99:ℝ)) ≤ w s :=
    intervalIntegral.integral_mono_on zero_le_one
      ((continuous_id.mul (continuous_const (y:=(0.99:ℝ)))).intervalIntegrable _ _)
      ((cont s).intervalIntegrable _ _) (fun t ht => mul_le_mul_of_nonneg_left (h t ht).1 ht.1)
  have a : w s ≤ ∫ t in (0:ℝ)..1, t :=
    intervalIntegral.integral_mono_on zero_le_one
      ((cont s).intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)
      (fun t ht => mul_le_of_le_one_right ht.1 (h t ht).2)
  rw [intervalIntegral.integral_mul_const,integral_id] at b
  rw [integral_id] at a
  constructor <;> linarith only [a,b]

def cell (n d : ℕ) (t : ℝ) :=
  ∑ i ∈ range n, (2:ℝ)^((power i d:ℝ) - (rate i:ℝ)*t)/w (rate i)

theorem moments (n d : ℕ) : (∫ t in (0:ℝ)..1, t*cell n d t) = spikes n d := by
  simp only [cell,mul_sum]
  unfold spikes
  apply Eq.trans (intervalIntegral.integral_finset_sum (by
    intro i _
    have h : Continuous (fun t : ℝ => (2:ℝ)^((power i d:ℝ) - (rate i:ℝ)*t)) :=
      continuous_const.rpow (by fun_prop) (fun _ => Or.inl (by norm_num))
    exact Continuous.intervalIntegrable (by fun_prop) _ _))
  apply sum_congr rfl
  intro i _
  have hg : (1:ℝ) ≤ rate i := by exact_mod_cast (show 1 ≤ rate i by have := bounds i; omega)
  have hw : 0 < w (rate i) := lt_of_lt_of_le (by positivity) (lower hg)
  rw [exactCell _ _ hw.ne',Real.rpow_intCast]

#print axioms slow
#print axioms base
#print axioms moments
end
end Periodic.PoleAmplitude
