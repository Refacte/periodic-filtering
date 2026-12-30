import PhaseAmounts
import PhaseOrbits
import PhaseLimits
import PhaseModulation
namespace Periodic.PhaseThirtySix
noncomputable section
open Real Filter Set Periodic.PhaseProfile Periodic.PhaseDisplacement Periodic.PhaseModulation
open scoped Topology
set_option maxHeartbeats 1200000

/-- Both exact rational centers at d = 64. Each orbit and all 37 scaled
polynomial coefficients have been evaluated or checked by the kernel. -/
theorem rows : Rows := by
  have he (t : ℚ) : PhaseRational.center t 64 = CriticalProgram.dyadic 64
      (PhaseRational.amount 36 1152 154 (CriticalNegative.units 154 1152)
        (CriticalRational.right t 154 1152)) := by
    have hv : CriticalPrecision.precision 64 1152 = 154 := by decide +kernel
    dsimp only [PhaseRational.center]
    rw [show CriticalPrecision.order 64 = 36 by rfl,
      show (32:ℕ)*36 = 1152 by rfl,hv]
  unfold Rows
  rw [he,he,PhaseOrbits.left,PhaseOrbits.right_one,PhaseOrbits.right_half]
  exact ⟨PhaseAmounts.one, PhaseAmounts.half⟩

theorem equation_six :
    (2003842556361964177/10^18 < Φ 1 ∧ Φ 1 < 2003842556361964178/10^18) ∧
    (4050499615/10^17 < Φ (3/2)-Φ 1+log (3/2)/log 2 ∧
      Φ (3/2)-Φ 1+log (3/2)/log 2 < 4050499616/10^17) :=
  six rows

theorem no_constant :
    ¬ ∃ c, Tendsto remainder (𝓝[>] (0:ℝ)) (𝓝 c) :=
  conclusion rows

theorem main :
    ContinuousOn Φ (Icc (1:ℝ) 2) ∧ StrictAntiOn Φ (Icc (1:ℝ) 2) ∧ Φ 2 = Φ 1 - 1 ∧
    liminf offset (𝓝[>] (0:ℝ)) = Φ 1-1 ∧ limsup offset (𝓝[>] (0:ℝ)) = Φ 1 ∧
    ¬ ∃ c, Tendsto remainder (𝓝[>] (0:ℝ)) (𝓝 c) :=
  ⟨PhaseProfile.continuity,decrease,PhaseSeam.seam,PhaseLimits.limits.1,
    PhaseLimits.limits.2,no_constant⟩

#print axioms rows
#print axioms equation_six
#print axioms no_constant
#print axioms main
end
end Periodic.PhaseThirtySix
