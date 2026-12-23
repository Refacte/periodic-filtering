import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter83.Fold83
set_option maxHeartbeats 1200000

def kernel (t : ℝ) := 3/32 - t*(1-t)/2
def firstTerm (t : ℝ) := (3/32)*t+(t^3-t)/6
def secondTerm (t : ℝ) := (3/64)*t+(t^4-t)/24
def dp (t : ℝ) := 3/32 + (3*t^2-1)/6

theorem roots :
    kernel (1/4)=0 ∧ kernel (3/4)=0 ∧
    firstTerm (1/4)= -1/64 ∧ firstTerm (3/4)=1/64 := by norm_num [kernel,firstTerm]

theorem secondSum : 4*(3*secondTerm (1/4)+secondTerm (3/4))=11/128 := by norm_num [secondTerm]

theorem firstShift :
    (-1/4:ℝ)*(-1/16)+firstTerm (1/4)=0 ∧
    (1/4:ℝ)*(-1/16)+firstTerm (3/4)=0 := by norm_num [firstTerm]

theorem secondShift :
    (-1/4:ℝ)*(7/384)+(-1/16)^2/2+dp (1/4)*(-1/16)=0 ∧
    (1/4:ℝ)*(17/384)+(-1/16)^2/2+dp (3/4)*(-1/16)=0 := by norm_num [dp]

theorem hatTerms :
    2*((3/4:ℝ)*(-1/16)-(1/4)*(-1/16))= -1/16 ∧
    2*((3/4:ℝ)*(7/384)-(1/4)*(17/384))=1/192 := by norm_num

theorem affineHat (x y : ℝ) :
    8*(3/4*(3*x/4+y/4)+1/4*(x/4+3*y/4))=5*x+3*y := by ring

theorem hatMargin {u l r : ℝ} (hl : -u ≤ l) (hr : -u ≤ r) :
    4*u ≤ 10*u+3*l+3*r := by linarith

theorem monotonicity (v : ℝ) :
    2*v-16*v^2-1/8 < 0 := by nlinarith [sq_nonneg (v-1/16)]

theorem opposing (x : ℝ) :
    8*(x/1536)^2/(1/32)=(x/96)^2 := by ring

theorem quinticConstant : ((40:ℝ)/96)^2=25/144 := by norm_num

theorem resolution {x y z : ℝ} (h : 16*x+y/96+11*z/128=0) :
    x= -y/1536-11*z/2048 := by linarith

theorem noiseBarrier {a b : ℝ} (ha : a ≤ -1/2) (hb : b ≤ 1/16) :
    a+b < -1/4 := by linarith

theorem splitBank (x : ℝ) (hx : 0 < x) :
    (x/2+2*x^2)^2/(x/2+x^2)=x/2+3*x^2+x^3/(1/2+x) := by
  field_simp
  ring

theorem difference (x r : ℝ) (hx : 0 < x) (hr : 0 < r) :
    (r^2*x)^3/(1/2+r^2*x)-(r+r^2)*(r*x)^3/(1/2+r*x)+r^3*x^3/(1/2+x) =
      r^3*(1-r)*(1-r^2)*x^3/(4*(1/2+x)*(1/2+r*x)*(1/2+r^2*x)) := by
  field_simp
  ring

#print axioms roots
#print axioms secondSum
#print axioms firstShift
#print axioms secondShift
#print axioms hatTerms
#print axioms affineHat
#print axioms hatMargin
#print axioms monotonicity
#print axioms opposing
#print axioms quinticConstant
#print axioms resolution
#print axioms noiseBarrier
#print axioms splitBank
#print axioms difference

end Filter83.Fold83
end
