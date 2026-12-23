import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
namespace Filter91.Tie91
set_option maxHeartbeats 1200000

/- Local identities and loss bounds for the third-order comparison. -/
theorem switchCubic (a b k e j : ℝ) (hk : k ≠ 0) (hj : j = -a/k) :
    2*a*b*j - a^2*(b+e*j)/k =
     3*(-a^2*b/k+e*a^3/(3*k^2)) := by
  rw [hj]
  field_simp
  ring

theorem tangentCubic (x h : ℝ) :
    (x+h)^3-x^3-3*x^2*h = h^3+3*h^2*x := by ring

theorem polarTerm (x y u v : ℝ) :
    (x+u)^2*(y+v)-x^2*y-(2*x*u*y+x^2*v) =
      u^2*v+2*u*x*v+u^2*y := by ring

theorem contraction (z b x : ℝ) :
    z*(b*(x^2-x))+b*(z^2-z)*x^2 = b*((z*x)^2-z*x) := by ring

theorem reflectedPivot (z a b c : ℝ) (h : a+b*z+c*z^2 = 0) (hz : z ≠ 0) :
    b+c*z = -a/z := by
  field_simp
  linarith

theorem reflectedEquation (z r a b : ℝ) (h : a+b*z+r*a*z^2=0) :
    a*(r*z)^2 + b*(r*z)+r*a = 0 := by
  linear_combination r*h

theorem copyCorrection (n d w : ℝ) :
    (n+1)*d*w+(n+1)*n/2*d^2 =
      n*d*w+n*(n-1)/2*d^2 + d*(w+n*d) := by ring

theorem changeVariable (m β Q C : ℝ) (hm : m ≠ 0) :
    2*(1/m)*(β*(1/m^2-1/m))*Q+(1/m)^3*C =
      (C+2*β*Q*(1-m))/m^3 := by
  field_simp
  ring

theorem prefixLoss (p d r c : ℝ) (hc : 0 < c) (h : c*r^2-d*r ≤ p) :
    -(d^2/(4*c)) ≤ p := by
  rw [← neg_div]
  apply (div_le_iff₀ (by positivity : 0 < 4*c)).mpr
  nlinarith [sq_nonneg (2*c*r-d), mul_le_mul_of_nonneg_left h hc.le]

theorem perturbMinimum (cost q c d L B x t : ℝ)
    (hd : 0 < d) (h : q+d*x^2+t*c-L*x-B ≤ cost) :
    q+t*c-B-L^2/(4*d) ≤ cost := by
  have g := prefixLoss (cost-q-t*c+B) L x d hd (by linarith)
  linarith

theorem tieSign (gap price e k : ℝ)
    (h : gap = e^3*(k+price)) (herr : |price| < -k) :
    (0 < e → gap < 0) ∧ (e < 0 → 0 < gap) := by
  have h' : k+price < 0 := by linarith [le_abs_self price]
  rw [h]
  constructor
  · exact fun he => mul_neg_of_pos_of_neg (by positivity) h'
  · intro he
    exact mul_pos_of_neg_of_neg (by rw [show e^3=e*e^2 by ring]; exact mul_neg_of_neg_of_pos he (sq_pos_of_ne_zero he.ne)) h'

theorem phaseSwitch (slope C u err : ℝ) (hd : slope < 0)
    (he : |err| < |slope*u+C|) :
    (u < -C/slope → 0 < slope*u+C+err) ∧
    (-C/slope < u → slope*u+C+err < 0) := by
  constructor
  · intro h
    have p := (lt_div_iff_of_neg hd).mp h
    rw [abs_of_pos (by linarith : 0 < slope*u+C)] at he
    linarith [neg_le_abs err]
  · intro h
    have p := (div_lt_iff_of_neg hd).mp h
    rw [abs_of_neg (by linarith : slope*u+C < 0)] at he
    linarith [le_abs_self err]

theorem ratioDerivative (D F R : ℝ → ℝ) (l d g : ℝ)
    (hf : HasDerivAt F d l) (hr : HasDerivAt R g l) (h1 : R l = 1)
    (h : ∀ x, D x = F x*(R x^2 - 1)) :
    HasDerivAt D (2*F l*g) l := by
  rw [funext h]
  have h0 := hf.mul ((hr.pow 2).sub_const 1)
  simp only [Pi.pow_apply, h1] at h0
  convert h0 using 1
  ring

#print axioms switchCubic
#print axioms tangentCubic
#print axioms polarTerm
#print axioms contraction
#print axioms reflectedPivot
#print axioms reflectedEquation
#print axioms copyCorrection
#print axioms changeVariable
#print axioms prefixLoss
#print axioms perturbMinimum
#print axioms tieSign
#print axioms phaseSwitch
#print axioms ratioDerivative

end Filter91.Tie91
end
