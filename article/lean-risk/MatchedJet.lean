import MatchedCell
namespace Periodic.MatchedJet
noncomputable section
open Real Set Periodic.MatchedCell
set_option maxHeartbeats 1500000
variable {x v : ℝ}

theorem angular (hv : 0 < v) (hx : -1 ≤ x) :
    HasDerivAt (fun t => 2/√v * arctan (√v/(2+t))) (-2/((2+x)^2+v)) x := by
  have hp : 0 < 2+x := by linarith
  have h := (hasDerivAt_const x (√v)).div ((hasDerivAt_id' x).const_add 2) hp.ne'
  convert h.arctan.const_mul (2/√v) using 1
  change _ = 2/√v*(1/(1+(√v/(2+x))^2)*((0*(2+x)-√v*1)/(2+x)^2))
  rw [div_pow,sq_sqrt hv.le]
  field_simp
  ring

theorem energy (hv : 0 < v) (hx : -1 ≤ x) :
    HasDerivAt (E v) (x/((2+x)^2+v)) x := by
  convert ((angular hv hx).add ((L_deriv hv x).div_const 2)).sub_const 1 using 1
  field_simp
  ring

theorem difference (hv : 0 < v) (hx : -1 ≤ x) :
    HasDerivAt (fun z => CriticalLog.E z - E v z)
      (x*(v/((2+x)^2*((2+x)^2+v)))) x := by
  have hp : 0 < 2+x := by linarith
  convert (critical_deriv hx).sub (energy hv hx) using 1
  field_simp
  ring

theorem loggap (hx : -1 ≤ x) :
    HasDerivAt (fun z : ℝ => z-2*log (1+z/2)) (x*(1/(2+x))) x := by
  have hp : 0 < 2+x := by linarith
  have hq : 0 < 1+x/2 := by linarith
  have hd := hasDerivAt_id' x
  convert hd.sub ((((hd.div_const 2).const_add 1).log hq.ne').const_mul 2) using 1
  field_simp
  ring

#print axioms angular
#print axioms energy
#print axioms difference
#print axioms loggap
end
end Periodic.MatchedJet
