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
namespace Filter82.Guard82
set_option maxHeartbeats 1200000

theorem stripSlope {x y v d u : ℝ} (hu : 0 < u)
    (hxy : u/64 ≤ y-x) (hv : 0 ≤ x-v)
    (hdiff : (y-v)^2/2 - (x-v)^2/2 ≤ 6/10^12*u*d) :
    x-v ≤ 384/10^12*d := by
  by_contra! hh
  nlinarith only [hdiff, sq_nonneg (y-x), mul_pos hu
    (sub_pos.mpr hh), mul_nonneg (sub_nonneg.mpr hxy) hv]

theorem center {x y d : ℝ} (hd : 0 < d) (hs : d = x+y)
    (h : |x^2-y^2| ≤ 4000/10^12*d^2) :
    49/100*d < x ∧ x < 51/100*d := by
  rcases abs_le.mp h with ⟨a,b⟩
  subst d
  constructor
  · by_contra! ht
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) hd.le, sq_pos_of_pos hd]
  · by_contra! ht
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) hd.le, sq_pos_of_pos hd]

theorem parabola {d x k t : ℝ} (hd : 0 < d) (ht : |t| ≤ 1536/10^12*d)
    (hk : x^2/2+t*x-64/10^12*d^2 ≤ k) (hx : d/100 ≤ |x|) : 0 < k := by
  have h := abs_le.mp ht
  rcases le_total 0 x with hh|hh
  · rw [abs_of_nonneg hh] at hx
    nlinarith [mul_le_mul_of_nonneg_right h.1 hh, mul_nonneg
      (sub_nonneg.mpr hx) hd.le,sq_nonneg (x-d/100),sq_pos_of_pos hd]
  · rw [abs_of_nonpos hh] at hx
    nlinarith [mul_le_mul_of_nonpos_right h.2 hh, mul_nonneg
      (sub_nonneg.mpr hx) hd.le,sq_nonneg (x+d/100),sq_pos_of_pos hd]

theorem contactSlope {d x p s : ℝ} (hd : 0 < d) (hx : 47/100*d ≤ x)
    (hp : -(1536/10^12)*d ≤ p)
    (hs : x+p-1600/10^12*d ≤ s) : d/3 < s := by linarith

theorem nextSample {s d g : ℝ} (hd : 0 < d) (hs : 2*d/5 ≤ s)
    (hg : s^2/2-s*d/25 ≤ g) : 0 < g := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s by linarith),sq_pos_of_pos hd]

theorem hatSign {m x : ℝ} (hm : 0 < m) (hu : x ≤ 2/5) :
    0 < (1-x)*(9*m/10)-x*m - m/16 := by
  nlinarith [mul_le_mul_of_nonneg_left hu hm.le]

theorem peakHat : (0:ℝ) < 2 * (2/5 - (2/5)^2/2) - 1/2 := by norm_num

theorem lowerComparison {m p l : ℝ} (hp : 0 ≤ p)
    (hl : l^2 ≤ 16) (h : -9*m/10-p*l^2/8 ≤ -m) :
    m ≤ 20*p := by
  nlinarith [mul_le_mul_of_nonneg_left hl hp]

theorem cutoff (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (6*t*(1-t))^2 ≤ 12*(3*t^2-2*t^3) := by
  nlinarith [mul_nonneg (show 0 ≤ t^3 by positivity) (show 0 ≤ 48-36*t by linarith)]

def smooth (t : ℝ) := 10*t^3-15*t^4+6*t^5
def speed (t : ℝ) := 30*t^2*(1-t)^2
def accel (t : ℝ) := 60*t*(1-t)*(1-2*t)

theorem smoothPartition (t : ℝ) : smooth t+smooth (1-t)=1 := by
  unfold smooth
  ring

theorem smoothEnds :
    smooth 0=0 ∧ smooth 1=1 ∧ speed 0=0 ∧ speed 1=0 ∧ accel 0=0 ∧ accel 1=0 := by
  norm_num [smooth,speed,accel]

theorem smoothDerivative (x : ℝ) : HasDerivAt smooth (speed x) x := by
  have h := hasDerivAt_id' x
  unfold smooth speed
  convert ((((h.pow 3).const_mul 10).sub ((h.pow 4).const_mul 15)).add
    ((h.pow 5).const_mul 6)) using 1
  try simp only [Pi.pow_apply, Pi.mul_apply]
  ring

theorem speedDerivative (x : ℝ) : HasDerivAt speed (accel x) x := by
  have h := hasDerivAt_id' x
  unfold speed accel
  convert (((h.pow 2).const_mul 30).mul ((h.const_sub 1).pow 2)) using 1
  try simp only [Pi.pow_apply]
  ring

theorem accelDerivative (x : ℝ) :
    HasDerivAt accel (60*(1-6*x+6*x^2)) x := by
  have h := hasDerivAt_id' x
  unfold accel
  convert (((h.const_mul 60).mul (h.const_sub 1)).mul ((h.const_mul 2).const_sub 1)) using 1
  try simp only [Pi.mul_apply]
  ring

theorem thirdBound {t : ℝ} (hl : 0 ≤ t) (hr : t ≤ 1) :
    |60*(1-6*t+6*t^2)| ≤ 60 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (t-1/2)]

theorem derivativeFromPositive {w d L : ℝ} (hl : 0 < L)
    (ht : ∀ t : ℝ, 0 ≤ w+d*t+L*t^2/2) : d^2 ≤ 2*L*w := by
  have h := ht (-d/L)
  field_simp at h
  nlinarith

theorem testCutoff {w d m L : ℝ} (hl : 0 ≤ L)
    (hd : d^2 ≤ 2*L*w) (hm : w ≤ m+21*|d|+L*21^2/2) :
    d^2 ≤ 4*L*m+2646*L^2 := by
  nlinarith [mul_le_mul_of_nonneg_left hm hl, sq_nonneg (|d|-42*L),sq_abs d]

#print axioms stripSlope
#print axioms center
#print axioms parabola
#print axioms contactSlope
#print axioms nextSample
#print axioms hatSign
#print axioms peakHat
#print axioms lowerComparison
#print axioms cutoff
#print axioms smoothPartition
#print axioms smoothEnds
#print axioms smoothDerivative
#print axioms speedDerivative
#print axioms accelDerivative
#print axioms thirdBound
#print axioms derivativeFromPositive
#print axioms testCutoff

end Filter82.Guard82
end
