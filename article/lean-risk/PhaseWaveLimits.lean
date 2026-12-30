import PhaseModulation
import PhaseSeam
namespace Periodic.PhaseWaveLimits
noncomputable section
open Real Filter Set Periodic.PhaseProfile Periodic.PhaseDisplacement
open Periodic.PhaseTarget Periodic.PhaseModulation
open scoped Topology
set_option maxHeartbeats 1200000
variable {x t : ℝ}

theorem continuous : ContinuousOn wave (Icc (1:ℝ) 2) := by
  have h : ContinuousOn Real.log (Icc (1:ℝ) 2) := by
    intro u hu
    exact (Real.continuousAt_log (by linarith [hu.1] : u ≠ 0)).continuousWithinAt
  exact PhaseProfile.continuity.add (h.div_const _)

theorem seam : wave 2 = wave 1 := by
  rw [wave,wave,PhaseSeam.seam,Real.log_one,
    div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  ring

theorem realize (ht : t ∈ Icc (1:ℝ) 2) :
    ∃ T : ℕ → ℝ, Tendsto T atTop (𝓝[>] (0:ℝ)) ∧
      Tendsto (remainder ∘ T) atTop (𝓝 (wave t)) := by
  rcases ht.2.eq_or_lt with h|h
  · rw [h,seam]
    exact ⟨_,PhasePaths.targets (fun _ => ⟨le_rfl,(by norm_num : (1:ℝ)<2)⟩),
      PhaseModulation.fixed le_rfl (by norm_num)⟩
  · exact ⟨_,PhasePaths.targets (fun _ => ⟨ht.1,h⟩),PhaseModulation.fixed ht.1 h⟩

theorem representation :
    ∀ᶠ T in 𝓝[>] (0:ℝ), remainder T - PhaseDisplacement.residual T ∈ wave '' Icc 1 2 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<2))] with T hp hu
  refine ⟨mant T,PhaseDisplacement.normalized hp hu,?_⟩
  have hh := PhaseModulation.identity (PhaseTarget.lower hp) (PhaseTarget.upper hp hu) (J T)
  rw [reconstruct] at hh
  rw [hh,wave,PhaseDisplacement.residual]
  ring

/-- The logarithmically centered cluster set is the compact image of the modulation. -/
theorem cluster :
    (∃ T : ℕ → ℝ, Tendsto T atTop (𝓝[>] (0:ℝ)) ∧
      Tendsto (remainder ∘ T) atTop (𝓝 x)) ↔ x ∈ wave '' Icc 1 2 := by
  constructor
  · rintro ⟨T,h,hc⟩
    have hh := hc.sub (small.comp h)
    rw [sub_zero] at hh
    exact (isCompact_Icc.image_of_continuousOn continuous).isClosed.mem_of_tendsto
      hh (h.eventually representation)
  · rintro ⟨t,ht,rfl⟩
    exact realize ht

#print axioms continuous
#print axioms seam
#print axioms realize
#print axioms representation
#print axioms cluster
end
end Periodic.PhaseWaveLimits
