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
namespace Filter84.Panel84
set_option maxHeartbeats 1200000

theorem transport (v d x : ℝ) :
    v - d*(x+1) = v-d*x-d := by ring

theorem meanDiff {w t L : ℝ} (hL : 0 ≤ L) :
    L*t*(w-t) ≤ L*w^2/4 := by
  nlinarith [mul_nonneg hL (sq_nonneg (2*t-w))]

theorem straddle {g t l M J : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) (hj : 0 ≤ J)
    (hm : 0 ≤ M) (ha : J*l ≤ t) (hb : M*t^2 ≤ 2*g) :
    J^2*(M*l^2/3) ≤ 2*g/3 := by
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul ha ha (mul_nonneg hj hl) ht) hm
  nlinarith

theorem resolution {H P G R L J : ℝ} (hp : P ≤ H) (hr : R ≤ H)
    (hg : G ≤ 16*R/3) (hl : L^2 ≤ R)
    (hd : J^2*(H-P) ≤ 2*(P+G)+4*G/3+L^2/3) :
    J^2*(H-P) ≤ 181*H/9 := by linarith

theorem inversion {H P J : ℝ} (hj : 21 < J^2)
    (hd : J^2*(H-P) ≤ 21*H) :
    H ≤ P*J^2/(J^2-21) := by
  rw [le_div_iff₀ (sub_pos.mpr hj)]
  nlinarith

theorem chord (v : ℝ) : |v| = -v+2*max 0 v := by
  rcases le_total v 0 with h|h
  · rw [max_eq_left h,abs_of_nonpos h];ring
  · rw [max_eq_right h,abs_of_nonneg h];ring

theorem tangent (v : ℝ) : |v| = v+2*max 0 (-v) := by
  have hh := chord (-v)
  rw [abs_neg, neg_neg] at hh
  exact hh

theorem hingeInterpolation {x y z a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (hz : z ≤ (1-a)*x+a*y) :
    max 0 z ≤ (1-a)*max 0 x+a*max 0 y := by
  have h := sub_nonneg.mpr hb
  exact max_le (add_nonneg (mul_nonneg h (le_max_left _ _))
    (mul_nonneg ha (le_max_left _ _))) (hz.trans (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)))

theorem geometricFirst {r a m : ℝ} (hr : r < 1) :
    a*(1-r)^2*((m+1)/(1-r)+r/(1-r)^2)=a*(1+m*(1-r)) := by
  have h := sub_pos.mpr hr
  field_simp
  ring

theorem polygonMoments (a b c m : ℝ) :
    m*(a-2*b+c)= (m*a-(m-1)*b) - ((m+1)*b-m*c) := by ring

theorem geometricMass {r a : ℝ} (hr : r < 1) :
    a*(1-r)^2/(1-r) = a*(1-r) := by
  have h := sub_pos.mpr hr
  field_simp

theorem foldedIdentity (z : ℝ) :
    (z^2/(-2)+1/8) - 1/12 + 4*z^3/3 - 1/32 =
      (z-1/4)^2*(8*z+1)/6 := by ring

#print axioms transport
#print axioms meanDiff
#print axioms straddle
#print axioms resolution
#print axioms inversion
#print axioms chord
#print axioms tangent
#print axioms hingeInterpolation
#print axioms geometricFirst
#print axioms polygonMoments
#print axioms geometricMass
#print axioms foldedIdentity

end Filter84.Panel84
end
