import MatchedCell
namespace Periodic.MatchedZero
noncomputable section
open Real Set Periodic.MatchedCell Periodic.CriticalLog
set_option maxHeartbeats 1500000
variable {x y : ℝ}

def slope (x : ℝ) := x^3*((3+x)/(4*(2+x)^2)+1/12)

theorem derivative (hx : -1 ≤ x) : HasDerivAt (residual B) (slope x) x := by
  have hd := ((critical_deriv hx).sub ((B_deriv _).comp x (F_deriv x))).add (B_deriv x)
  have hp : 0 < 2+x := by linarith
  convert hd using 1
  unfold slope CriticalChains.F
  field_simp
  ring

theorem base : residual B 0 = 0 := by
  norm_num [CriticalLog.residual,CriticalLog.E,B,CriticalChains.F]

theorem factor (hx : -1 ≤ x) :
    |slope x| = |x|^3*((3+x)/(4*(2+x)^2)+1/12) := by
  have hp : 0 < 3+x := by linarith
  unfold slope
  rw [abs_mul,abs_pow,abs_of_pos (by positivity : 0 < (3+x)/(4*(2+x)^2)+1/12)]

theorem first (hx : -1 ≤ x) : |slope x| ≤ (7/12)*|x|^3 := by
  have hp : 0 < 2+x := by linarith
  rw [factor hx, mul_comm (7/12:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  field_simp
  nlinarith [mul_nonneg (by linarith : 0 ≤ x+1) (by linarith : 0 ≤ 2*x+5)]

theorem second (hx : 0 ≤ x) : |slope x| ≤ (13/48)*x^3 := by
  have hp : 0 < 2+x := by linarith
  rw [factor (by linarith : -1 ≤ x), abs_of_nonneg hx, mul_comm (13/48:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  field_simp
  nlinarith

theorem left (hx : -1 ≤ x) (h : x ≤ y) (hy : y ≤ 0) :
    |residual B y - residual B x| ≤ 7/12*|x|^3*(y-x) := by
  have hs : ∀ z ∈ Icc x y, HasDerivWithinAt (residual B) (slope z) (Icc x y) z :=
    fun z hz => (derivative (hx.trans hz.1)).hasDerivWithinAt
  have hb : ∀ z ∈ Icc x y, ‖slope z‖ ≤ (7/12)*|x|^3 := by
    intro z hz
    rw [Real.norm_eq_abs]
    apply le_trans (first (hx.trans hz.1))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_of_nonpos (hz.2.trans hy),abs_of_nonpos (h.trans hy)]
    exact neg_le_neg hz.1
  have hl := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le hs hb
    (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)] at hl

theorem right (hx : 0 ≤ x) (h : x ≤ y) :
    |residual B x - residual B y| ≤ 13/48*y^3*(y-x) := by
  have hs : ∀ z ∈ Icc x y, HasDerivWithinAt (residual B) (slope z) (Icc x y) z :=
    fun z hz => (derivative (by linarith [hz.1])).hasDerivWithinAt
  have hb : ∀ z ∈ Icc x y, ‖slope z‖ ≤ (13/48)*y^3 := by
    intro z hz
    rw [Real.norm_eq_abs]
    exact (second (hx.trans hz.1)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hx.trans hz.1) hz.2 3) (by norm_num))
  have hl := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le hs hb
    (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
  rw [abs_sub_comm]
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)] at hl

#print axioms derivative
#print axioms base
#print axioms factor
#print axioms first
#print axioms second
#print axioms left
#print axioms right
end
end Periodic.MatchedZero
