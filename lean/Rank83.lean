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
namespace Filter83.Rank83
set_option maxHeartbeats 1200000

def detH (a b c d e : ℝ) := a*c*e-a*d^2-b^2*e+2*b*c*d-c^3

theorem lastActive (a b c : ℝ) : detH a b c 0 0 = -c^3 := by unfold detH; ring

theorem rankTwo {a b c d e p q : ℝ}
    (hc : c=p*b+q*a) (hd : d=p*c+q*b) (he : e=p*d+q*c) :
    detH a b c d e=0 := by
  rw [he,hd,hc]
  unfold detH
  ring

theorem twoRates (a b r s : ℝ) :
    a*r^2+b*s^2=(r+s)*(a*r+b*s)-r*s*(a+b) := by ring

theorem obstruction {a b c p q : ℝ} (hc : c ≠ 0)
    (h1 : c=p*b+q*a) (h2 : 0=p*c+q*b) (h3 : 0=p*0+q*c) : False := by
  have h := rankTwo h1 h2 h3
  rw [lastActive] at h
  exact (pow_ne_zero 3 hc) (neg_eq_zero.mp h)

theorem recurrence {a b c d e : ℝ} (r s : ℝ)
    (h : c=(r+s)*b-r*s*a) (k : d=(r+s)*c-r*s*b) (l : e=(r+s)*d-r*s*c) :
    detH a b c d e=0 := by
  apply rankTwo (p:=r+s) (q:=-(r*s)) <;> linarith

theorem switchControl {j w h : ℝ} (hj : 0 ≤ j) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hcharge : w^2 ≤ 2*h*j ∨ w ≤ 10*j) :
    w^2 ≤ 2*h*j+100*j^2 := by
  rcases hcharge with l|l
  · nlinarith [sq_nonneg j]
  · nlinarith [mul_nonneg hh hj, mul_nonneg (sub_nonneg.mpr l)
      (show 0 ≤ 10*j+w by linarith)]

theorem patch {x y z h : ℝ} (hz : z= x + (1-y)*h) :
    (z-(1-y)*(x+h)) = x-(1-y)*x := by rw [hz]; ring

theorem threeCuts {A B C L ξ E : ℝ} (hl : 0 ≤ L) (hx : 0 ≤ ξ)
    (ha : A ≤ L) (hb : B ≤ E+L*ξ*A) (hc : C ≤ E+L*ξ*B) :
    C ≤ (1+L*ξ)*E + L^3*ξ^2 := by
  have h := mul_nonneg hl hx
  have h1 : B ≤ E+L*ξ*L := by linarith [mul_le_mul_of_nonneg_left ha h]
  linarith [mul_le_mul_of_nonneg_left h1 h]

theorem affineRecovery {x y a b d : ℝ} (hd : d=a-b) :
    d*x = a*(x+y*b)-b*(x+y*a) := by rw [hd];ring

theorem absRecovery {x y a b : ℝ} (hu : |a| ≤ 1) (hv : |b| ≤ 1)
    (hh : 1/40 ≤ |a-b|) :
    |x| ≤ 40*(|x+y*a|+|x+y*b|) := by
  have h := abs_add_le (a*(x+y*b)) (-(b*(x+y*a)))
  rw [abs_neg, ← sub_eq_add_neg] at h
  rw [← affineRecovery (x:=x) (y:=y) (a:=a) (b:=b) rfl,
      abs_mul,abs_mul,abs_mul] at h
  nlinarith [mul_le_mul_of_nonneg_right hu (abs_nonneg (x+y*b)),
    mul_le_mul_of_nonneg_right hv (abs_nonneg (x+y*a)),
    mul_le_mul_of_nonneg_right hh (abs_nonneg x)]

#print axioms lastActive
#print axioms rankTwo
#print axioms twoRates
#print axioms obstruction
#print axioms recurrence
#print axioms switchControl
#print axioms patch
#print axioms threeCuts
#print axioms affineRecovery
#print axioms absRecovery

end Filter83.Rank83
end
