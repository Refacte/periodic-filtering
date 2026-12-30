import PhaseExtreme
import PhasePaths
import PhaseSeam
namespace Periodic.PhaseLimits
noncomputable section
open Real Filter Set Periodic.PhaseProfile Periodic.PhaseDisplacement Periodic.PhaseExtreme
open scoped Topology
set_option maxHeartbeats 1200000
variable {x : ℝ}

/-- The full cluster interval, with t=2 approached strictly from below. -/
theorem cluster :
    (∃ T : ℕ → ℝ, Tendsto T atTop (𝓝[>] (0:ℝ)) ∧
      Tendsto (offset ∘ T) atTop (𝓝 x)) ↔ x ∈ Icc (Φ 1-1) (Φ 1) := by
  rw [← PhaseSeam.seam]
  constructor
  · rintro ⟨T,h,hc⟩
    obtain ⟨a,b⟩ := subsequence h hc
    exact ⟨envelope.1.trans a,b.trans envelope.2⟩
  · intro hx
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 2)
      PhaseProfile.continuity hx
    exact PhasePaths.realize ht

theorem limits :
    liminf offset (𝓝[>] (0:ℝ)) = Φ 1-1 ∧ limsup offset (𝓝[>] (0:ℝ)) = Φ 1 := by
  rw [← PhaseSeam.seam]
  obtain ⟨_,h,hc⟩ := PhasePaths.realize (show (2:ℝ) ∈ Icc 1 2 by norm_num)
  obtain ⟨_,h',hc'⟩ := PhasePaths.realize (show (1:ℝ) ∈ Icc 1 2 by norm_num)
  exact ⟨le_antisymm (subsequence h hc).1 envelope.1,
    le_antisymm envelope.2 (subsequence h' hc').2⟩

theorem oscillation : limsup offset (𝓝[>] (0:ℝ)) - liminf offset (𝓝[>] (0:ℝ)) = 1 := by
  rw [limits.1,limits.2]
  ring

#print axioms cluster
#print axioms limits
#print axioms oscillation
end
end Periodic.PhaseLimits
