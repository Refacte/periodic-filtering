import PhaseTable
namespace Periodic.PhaseAmounts
noncomputable section
open Periodic.PhaseRational Periodic.CriticalProgram
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

theorem one :
    dyadic 64 (PhaseRational.amount 36 1152 154
      (-39344386847400413274426687448733621208808122) 39811986284685983569139917343157320581314581) =
      295714966409736486887/2^67 := by
  rw [PhaseRational.amount,PhaseTable.scan_eq,PhaseTable.scan_eq]
  decide +kernel

theorem half :
    dyadic 64 (PhaseRational.amount 36 1152 154
      (-39344386847400413274426687448733621208808122) 39832279428586951161457756199079937320416379) =
      418779488078112825165/2^68 := by
  rw [PhaseRational.amount,PhaseTable.scan_eq,PhaseTable.scan_eq]
  decide +kernel

#print axioms one
#print axioms half
end
end Periodic.PhaseAmounts
