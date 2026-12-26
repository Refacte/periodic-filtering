import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace Filter103.FoldScale103
set_option maxHeartbeats 2000000

theorem coordDerivative (u r rp l du : ℝ) (hu : 0 < u) (hr : r < u)
    (h : du-u^2/2-rp*l-r*du/u+r*u=0) :
    du=(u^2/2-r*u+rp*l)/(1-r/u) := by
  have hpos : 0 < 1-r/u := sub_pos.mpr ((div_lt_one hu).mpr hr)
  apply (eq_div_iff hpos.ne').mpr
  linear_combination h

theorem pPrime (p r u : ℝ) (h : 2*p+u=r) : p=(r-u)/2 := by linarith

theorem pSecond (p r u v q a : ℝ) (h : 2*p+u=r)
    (h₂ : q+2*p^2+2*p*u+v=a) :
    q=a-r^2/2-v+u^2/2 := by
  rw [pPrime p r u h] at h₂
  linarith

theorem constantSplit (p q r w v : ℝ) :
    p/2+q/2+5/48+r/4-w/4-v/2 =
    ((p+q)/2+5/48+r/4)-w/4-v/2 := by ring

theorem collectSquare (r b w c k l : ℝ) :
    (r*l+b+w)^2/8-c*l/2+k =
    r^2/8*l^2+(r*(b+w)/4-c/2)*l+((b+w)^2/8+k) := by ring

theorem cutoffSlack (x r c : ℝ) (hx : 0 < x) (h : c*r*x^2 ≤ 1) :
    c*r*x ≤ 1/x := by
  rw [le_div_iff₀ hx]
  linarith

theorem baseSummation (x : ℝ) (hx : 100 ≤ x) :
    12*(1+x/23) ≤ x := by linarith

theorem variationSummation (x : ℝ) (hx : 100 ≤ x) :
    x^2*(1+x/21) ≤ x^3 := by
  rw [show x^3=x^2*x by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)

theorem propagatedError (k w s kp wp sp d : ℝ)
    (hk : |k-kp| ≤ d) (hw : |w-wp| ≤ d) (hs : |s-sp| ≤ d) :
    |(k-w/4-s/2)-(kp-wp/4-sp/2)| ≤ 7*d/4 := by
  rw [abs_le] at hk hw hs ⊢
  constructor <;> linarith

#print axioms coordDerivative
#print axioms pPrime
#print axioms pSecond
#print axioms constantSplit
#print axioms collectSquare
#print axioms cutoffSlack
#print axioms baseSummation
#print axioms variationSummation
#print axioms propagatedError

end Filter103.FoldScale103
end
