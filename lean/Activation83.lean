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
namespace Filter83.Activation83
set_option maxHeartbeats 1200000

def q : ℝ := 63/3200
def t : ℝ := 1/20
def d : ℝ := 273/800000
def force (μ : ℝ) := 7/240 * max 0 (μ-26/25)
def u (μ : ℝ) := -q*μ/3+9*t*force μ/2
def v (μ : ℝ) := -q*μ/3-7*t*force μ/2

theorem shortArc : ((7:ℝ)/40)*(9/40)/2=q ∧
    (2:ℝ)/5-2*(9/40-7/40)=3/10 ∧ -(3/20)*t+t^2/2 = -1/160 := by
  norm_num [q,t]

theorem longArc : ((3:ℝ)/40)*(21/40)/2=q ∧
    (3:ℝ)/5-2*(21/40-3/40) = -3/10 := by norm_num [q]

theorem shortJet (x y : ℝ) :
    -(2/5:ℝ)^2*(x+y)/(8*(1/20))-(1/20)*(x-y)/8= -(65*x+63*y)/160 ∧
    (2/5:ℝ)^2*(x+y)/(8*(1/20))-(1/20)*(x-y)/8=(63*x+65*y)/160 := by
  constructor <;> ring

theorem longJet (x y : ℝ) :
    -(3/5:ℝ)^2*(x+y)/(8*(9/20))-(9/20)*(y-x)/8= -(7*x+25*y)/160 ∧
    (3/5:ℝ)^2*(x+y)/(8*(9/20))-(9/20)*(y-x)/8=(25*x+7*y)/160 := by
  constructor <;> ring

theorem contactEquations (μ : ℝ) :
    7*u μ+9*v μ= -16*q*μ/3 ∧
    9*u μ+7*v μ= -16*q*μ/3+16*t*force μ := by
  unfold u v
  constructor <;> ring

theorem fit (μ : ℝ) :
    -2*q*(2/5)*μ/3+(63*u μ+65*v μ)/160 =
      -q*(2/5+3/5/3)*μ-(7*u μ+25*v μ)/160 ∧
    -q*(2/5+2*(3/5)/3)*μ+(25*u μ+7*v μ)/160 =
      -q*μ-q*(2/5)*μ/3-(65*u μ+63*v μ)/160+t*force μ := by
  unfold u v
  constructor <;> ring

theorem uniqueFit {x y b μ : ℝ} (h : 7*x+9*y= -16*q*μ/3)
    (l : 9*x+7*y= -16*q*μ/3+16*t*b) :
    x= -q*μ/3+9*t*b/2 ∧ y= -q*μ/3-7*t*b/2 := by
  constructor <;> linarith

theorem contact (μ : ℝ) :
    0 ≤ force μ ∧ 0 ≤ d+t*u μ ∧ (d+t*u μ)*force μ = 0 := by
  unfold u force q t d
  rcases le_total μ (26/25) with h|h
  · rw [max_eq_left (by linarith : μ-26/25 ≤ 0)]
    constructor
    · norm_num
    constructor
    · linarith
    · ring
  · rw [max_eq_right (by linarith : 0 ≤ μ-26/25)]
    constructor
    · linarith
    constructor
    · linarith
    · ring

theorem contactScale {μ p : ℝ} (hp : 0 ≤ p) :
    p*force μ=7/240*max 0 (p*μ-(26/25)*p) := by
  unfold force
  rcases le_total μ (26/25) with h|h
  · rw [max_eq_left (by linarith : μ-26/25 ≤ 0),
        max_eq_left (by nlinarith : p*μ-26/25*p ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : 0 ≤ μ-26/25),
        max_eq_right (by nlinarith : 0 ≤ p*μ-26/25*p)]
    ring

theorem tilt (x : ℝ) :
    (x/2+2*x^2)-(26/25)*(x/2+x^2)=x*(48*x-1)/50 := by ring

theorem penalty {z D : ℝ} (h : z ≤ 0) :
    D*max 0 (-z)-z*(-D)=0 := by
  rw [max_eq_right (neg_nonneg.mpr h)]
  ring

theorem cubic (l r z y x : ℝ) :
    (y-l)*(y-r)*((1+x*z)/2+x*(y+l+r)/6)=
    (y-l)*(y-r)/2+x*(z*(y-l)*(y-r)/2 +
      (y^3-(l^2+l*r+r^2)*y+l*r*(l+r))/6) := by ring

#print axioms shortArc
#print axioms longArc
#print axioms shortJet
#print axioms longJet
#print axioms contactEquations
#print axioms fit
#print axioms uniqueFit
#print axioms contact
#print axioms contactScale
#print axioms tilt
#print axioms penalty
#print axioms cubic

end Filter83.Activation83
end
