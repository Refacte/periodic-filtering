import CriticalLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Real.Sqrt
namespace Periodic.MatchedCell
noncomputable section
open Real Set
set_option maxHeartbeats 1500000
variable {x y v : ℝ}

def B (x : ℝ) := x/4-x^2/12

def L (v x : ℝ) := log (((2+x)^2+v)/4)

/-- The positive-parameter formulas use CriticalLog.E and CriticalLog.residual B
for their continuous extensions to parameter zero. -/
def E (v x : ℝ) := 2/√v * arctan (√v/(2+x)) + L v x/2 - 1

def R (v x : ℝ) :=
  E v x - B (x+(x^2+v)/2) + B x + v/12 - v*L v x/12

def H (v z : ℝ) :=
  2/√v * (arctan (√v) + arctan (√v/z)) - log ((z^2+v)/(1+v))/2

theorem B_deriv (x : ℝ) : HasDerivAt B (1/4-x/6) x := by
  have h := ((hasDerivAt_id' x).div_const 4).sub (((hasDerivAt_id' x).pow 2).div_const 12)
  convert h using 1
  norm_num
  ring

theorem F_deriv (x : ℝ) : HasDerivAt CriticalChains.F (1+x) x := by
  have h := (hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).div_const 2)
  convert h using 1
  norm_num

theorem critical_deriv (hx : -1 ≤ x) :
    HasDerivAt CriticalLog.E (x/(2+x)^2) x := by
  have hp : 0 < 2+x := by linarith
  have hq : 0 < 1+x/2 := by linarith
  have hd := hasDerivAt_id' x
  have h1 := (hasDerivAt_const x (2:ℝ)).div (hd.const_add 2) hp.ne'
  have h2 := ((hd.div_const 2).const_add 1).log hq.ne'
  convert (h1.add h2).sub_const 1 using 1
  change _ = (0 * (2+x) - 2*1)/(2+x)^2 + 1/2/(1+x/2)
  field_simp
  ring

theorem L_deriv (hv : 0 < v) (x : ℝ) :
    HasDerivAt (L v) (2*(2+x)/((2+x)^2+v)) x := by
  have h := (((((hasDerivAt_id' x).const_add 2).pow 2).add_const v).div_const 4).log
    (by dsimp; positivity)
  convert h using 1
  norm_num
  field_simp

#print axioms B_deriv
#print axioms F_deriv
#print axioms critical_deriv
#print axioms L_deriv
end
end Periodic.MatchedCell
