import GridRatio
namespace Periodic.GridTangent
noncomputable section
set_option maxHeartbeats 1200000
variable {u w d A C s z : ℝ}

theorem estimate (hd : 0 ≤ d) (hd' : d ≤ w) (hz : |z| ≤ u/128)
    (ha : |A-z+s*d| ≤ d^2/64)
    (hc : |C-z-s*(w-d)| ≤ (w-d)^2/64) :
    |w*A-d*(A-C)| ≤ w*(w^2/256+u/128) := by
  have hw := hd.trans hd'
  have hw' := sub_nonneg.mpr hd'
  have h : w*A-d*(A-C) = w*z+((w-d)*(A-z+s*d)+d*(C-z-s*(w-d))) := by ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hw]
  apply (add_le_add (mul_le_mul_of_nonneg_left hz hw) (abs_add_le _ _)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hd,abs_of_nonneg hw']
  apply (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left ha hw')
    (mul_le_mul_of_nonneg_left hc hd))).trans
  linarith only [mul_nonneg hw (sq_nonneg (2*d-w))]

theorem residual {f g l : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ w) (hz : |z-(l+d)| ≤ u/128)
    (ha : |f-z+s*d| ≤ d^2/64)
    (hc : |g-z-s*(w-d)| ≤ (w-d)^2/64) :
    |w*(f-l)-d*((f-l)-(g-(l+w)))| ≤ w*(w^2/256+u/128) := by
  apply estimate hd hd' hz (s := s-1)
  · convert ha using 2
    ring
  · convert hc using 2
    ring

theorem lipschitz {f g l : ℝ}
    (h : |g-f| ≤ w/8) : 7*w/8 ≤ (f-l)-(g-(l+w)) := by
  linarith only [(abs_le.mp h).2]

#print axioms estimate
#print axioms residual
#print axioms lipschitz
end
end Periodic.GridTangent
