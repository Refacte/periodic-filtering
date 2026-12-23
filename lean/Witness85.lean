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
namespace Filter85.Witness85
set_option maxHeartbeats 1200000

theorem terminalSlack {v : ℝ} (h : |v| ≤ 1/8) :
    v^2+2*|v| ≤ 1-47/64 := by
  nlinarith [sq_abs v, mul_le_mul h h (abs_nonneg _) (by norm_num)]

theorem blend {x y v w t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (t*x+(1-t)*y)^2+4*|t*v+(1-t)*w| ≤
    t*(x^2+4*|v|)+(1-t)*(y^2+4*|w|) := by
  have a := abs_add_le (t*v) ((1-t)*w)
  rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr hu)] at a
  nlinarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (x-y))]

theorem feasible {e : ℝ} (he : 0 ≤ e) :
    let t := (47/64)/(e+47/64)
    t*(1+e)+(1-t)*(1-47/64) = 1 := by
  dsimp
  have h : 0 < e+47/64 := by linarith
  field_simp
  ring

theorem correction {d u p s : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1)
    (hv : |u| ≤ 1) (hp : 4*|p| ≤ d) (hs : |s| ≤ 1) :
    |(1-d)*u - 4*(1-d)*p*s| ≤ 1 := by
  have h1 := abs_sub ((1-d)*u) (4*(1-d)*p*s)
  simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu), abs_of_pos (show (0:ℝ)<4 by norm_num)] at h1
  have h2 := mul_le_of_le_one_right (abs_nonneg p) hs
  have h3 := mul_le_of_le_one_right (sub_nonneg.mpr hu) hv
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*(1-d) by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu)]

theorem twoMoments (d p u v : ℝ) :
    let q := 4*(1-d)*p
    (1-d)*u-q*(1/2-1/2)=(1-d)*u ∧
    (1-d)*(v+p)-q*(3/8-1/8)=(1-d)*v := by
  dsimp
  constructor <;> ring

theorem endpointCharge {R H U V A d e : ℝ}
    (hp : H-V ≤ A) (hd : V-R ≤ d) (he : U-H ≤ e) :
    U-R ≤ A+d+e := by linarith

theorem shellResolution {H P G R J : ℝ} (hp : P ≤ H) (hr : R ≤ H)
    (hg : G ≤ 16*R/3)
    (hd : J^2*(H-P) ≤ (P+G)/8+3*G/4) :
    J^2*(H-P) ≤ 115*H/24 := by linarith

theorem oldResolution {H P G R J L : ℝ} (hp : P ≤ H) (hr : R ≤ H)
    (hg : G ≤ 16*R/3) (hl : L^2 ≤ R)
    (hd : J^2*(H-P) ≤ 2*(P+G)+4*G/3+L^2/6) :
    J^2*(H-P) ≤ 181*H/9 := by nlinarith [sq_nonneg L]

#print axioms terminalSlack
#print axioms blend
#print axioms feasible
#print axioms correction
#print axioms twoMoments
#print axioms endpointCharge
#print axioms shellResolution
#print axioms oldResolution

end Filter85.Witness85
end
