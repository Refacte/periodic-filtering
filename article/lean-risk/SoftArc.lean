import LogScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Periodic.SoftArc
noncomputable section
set_option maxHeartbeats 2000000

/-- A clipped negative interval of length at least g. The distance d to
its nearer end controls the product of the distances l and r. -/
theorem distance {l r d g : ℝ} (hd : 0 ≤ d) (dl : d ≤ l) (dr : d ≤ r)
    (span : g ≤ l+r) : g*d ≤ 2*l*r := by
  have hl := hd.trans dl
  have hr := hd.trans dr
  linarith only [mul_le_mul_of_nonneg_right span hd,
    mul_le_mul_of_nonneg_left dr hl,mul_le_mul_of_nonneg_left dl hr]

/-- Weighted two-cell estimate using lower bounds P_i*g_i for the
curvature times the length of the negative interval in each cell. -/
theorem incident {p q a b E : ℝ} (hp : 0 < p) (hq : 0 < q)
    (energy : p*a^2+q*b^2 ≤ 16*E) :
    (a+b)^2 ≤ 16*(1/p+1/q)*E := by
  have aux : (a+b)^2 ≤ (1/p+1/q)*(p*a^2+q*b^2) := by
    field_simp
    linarith only [sq_nonneg (p*a-q*b)]
  linarith only [aux,mul_le_mul_of_nonneg_left energy (show 0 ≤ 1/p+1/q by positivity)]

/-- Exact positive root for the square-root error inequality. -/
theorem solve {E A T : ℝ} (he : 0 ≤ E) (h : E ≤ A+T*Real.sqrt E) :
    Real.sqrt E ≤ T/2 + Real.sqrt (A+T^2/4) := by
  have f : (Real.sqrt E-T/2)^2 ≤ A+T^2/4 := by linarith only [h,Real.sq_sqrt he]
  linarith only [Real.le_sqrt_of_sq_le f]

/-- With no multiplier defect the bound is linear in slack defects. -/
theorem linear {E T : ℝ} (ht : 0 ≤ T) (h : E ≤ T*Real.sqrt E) :
    Real.sqrt E ≤ T := by
  by_cases he : E ≤ 0
  · rwa [Real.sqrt_eq_zero_of_nonpos he]
  · have p : 0 < E := lt_of_not_ge he
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr p)
    linarith only [Real.sq_sqrt p.le,h]

#print axioms distance
#print axioms incident
#print axioms solve
#print axioms linear
end
end Periodic.SoftArc
