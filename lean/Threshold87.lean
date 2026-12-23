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
namespace Filter87.Threshold87
set_option maxHeartbeats 1200000

theorem onsetPolynomial {z : ℝ} (h : 0 ≤ z) (h4 : z ≤ 4) :
    let B := 7/45+7*z/720-z^2/480-7*z^3/32400-z^4/259200
    let Y := 1+2*z/3+2*z^2/15+4*z^3/315
    let U := 2/3+2*z/15+4*z^2/245
    let V := 2/3+4*z/15+36*z^2/665
    0 < B*Y^2*(2*Y-1)-2*z*U^2*V := by
  intro B Y U V
  have hz : 0 ≤ 4-z := sub_nonneg.mpr h4
  have he : B*Y^2*(2*Y-1)-2*z*U^2*V =
      ((26*z-29)^2+333/2)/6500 + 63/1000*z*(z-1)^2
      + (1/1800 + 17/18000*z + 133/324000*z^2 + 320647/452466000*z^3
        + 161933411/3619728000*z^4 + 887942183/66512502000*z^5
        + 167790761143/125708628780000*z^6)
      + (4-z)*z^6*(11985852013/62854314390000 + 1919317/27005076000*z
        + 89507/8439086250*z^2 + 19709/21097715625*z^3
        + 4211/84390862500*z^4 + 61/42195431250*z^5 + 1/63293146875*z^6) := by
    unfold B Y U V
    ring
  rw [he]
  positivity

theorem lowerDerivative (z : ℝ) :
    let H := z/6-z^2/180-z^3/1080
    let dH := 1/6-z/90-z^2/360
    (1+z/6+z^2/120)*H/2+(1+z/2+z^2/24)*dH-1/6 =
    z*(7/45+7*z/720-z^2/480-7*z^3/32400-z^4/259200) := by
  dsimp
  ring

theorem strictGap {J J₀ d D : ℝ} (ha : J ≤ J₀-d^2*D)
    (hb : J₀ ≤ 0) (hd : 0 < d) (hp : 0 < D) : J < 0 := by
  have ht : 0 < d^2*D := by positivity
  linarith

theorem logCost {y v : ℝ} (h : 1 ≤ y) :
    2*v/(2*y-1)-2*v/y^2 = 2*(y-1)^2*v/(y^2*(2*y-1)) := by
  have hy : 0 < y := by linarith
  have ht : 0 < 2*y-1 := by linarith
  field_simp
  ring
#print axioms onsetPolynomial
#print axioms lowerDerivative
#print axioms strictGap
#print axioms logCost

end Filter87.Threshold87
end
