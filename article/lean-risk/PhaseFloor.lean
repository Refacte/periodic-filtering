import PhaseThirtySix
import PhaseBest
namespace Periodic.PhaseFloor
noncomputable section
open Real Filter Set Periodic.PhaseProfile Periodic.PhasePeak
open Periodic.PhaseModulation
open scoped Topology
set_option maxHeartbeats 1200000

/-- A positive uniform lower bound on the best constant correction. -/
theorem floor (c : ℝ) : 4050499615/(2*10^17) < worst c := by
  have h := PhaseThirtySix.equation_six.2.1
  have a := (abs_le.mp (lower c (show (1:ℝ) ∈ Icc 1 2 by norm_num))).1
  have b := (abs_le.mp (lower c (show (3/2:ℝ) ∈ Icc 1 2 by norm_num))).2
  rw [wave,log_one,zero_div,add_zero] at a
  rw [wave] at b
  linarith

theorem arbitrarily_small (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ T < δ ∧ 4050499615/(2*10^17) < |remainder T-c| := by
  by_contra! h
  apply (not_le_of_gt (floor c))
  unfold worst
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun z => abs_nonneg (remainder z-c)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with T hp hu
  exact h T hp hu

theorem minimax : ∃ c₀ : ℝ, 4050499615/(2*10^17) < worst c₀ ∧
    ∀ c : ℝ, worst c = worst c₀ + |c-c₀| := by
  obtain ⟨c₀,h⟩ := PhaseBest.optimizer
  exact ⟨c₀,floor c₀,h⟩

#print axioms floor
#print axioms arbitrarily_small
#print axioms minimax
end
end Periodic.PhaseFloor
