import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import MatchedOrbit
namespace Periodic.MatchedScale
open Real
noncomputable section
set_option maxHeartbeats 1200000
variable {u v J c : ℝ}

theorem circle (hv : 0 < v) : (2*π/√v)^2*v = 4*π^2 := by
  rw [div_pow, Real.sq_sqrt hv.le, div_mul_cancel₀ _ hv.ne']
  ring

theorem size (hJ : 20 ≤ J) (hv : 0 < v) (hl : J-1 ≤ u) (he : u^2*v = 4*π^2) :
    J^2*v ≤ 45 := by
  have h : 19/20*J ≤ u := by linarith
  have h1 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ 19/20*J) h 2) hv.le
  have h2 : π^2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  linarith only [h1,h2,he]

theorem displacement (hJ : 20 ≤ J) (hl : J-1 ≤ u) (hu : u ≤ J+8) :
    |u^2-J*(J-2)| ≤ 22*J := by
  have h : 0 ≤ u+J := by linarith
  have h1 := mul_le_mul_of_nonneg_right hl h
  have h2 := mul_le_mul_of_nonneg_right hu h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem correction (hJ : 20 ≤ J) (hv : 0 < v) (hl : J-1 ≤ u) (hu : u ≤ J+8)
    (he : u^2*v = 4*π^2) :
    |π^2/(3*J) - (J-2)*v/12| ≤ 83/J^2 := by
  have h0 : 0 < J := by linarith
  have h1 : π^2/(3*J) - (J-2)*v/12 = (u^2-J*(J-2))*v/(12*J) := by
    field_simp
    linarith only [he]
  rw [h1, abs_div, abs_mul, abs_of_pos hv, abs_of_pos (by positivity : 0 < 12*J)]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (displacement hJ hl hu) hv.le) (by positivity))
  field_simp
  linarith only [size hJ hv hl he]

/-- A weaker window than Theorem 33 suffices once the projected sum
    gives a constant of twenty in the first estimate. -/
theorem close (hJ : 20 ≤ J) (hv : 0 < v) (hl : J-1 ≤ u) (hu : u ≤ J+8)
    (he : u^2*v = 4*π^2) (h : |u-J-c+(J-2)*v/12| ≤ 20*v) :
    |u-J-c+π^2/(3*J)| ≤ 1000/J^2 := by
  have hj : 0 < J := by linarith
  have h1 := correction hJ hv hl hu he
  have h2 : 20*v ≤ 900/J^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [size hJ hv hl he]
  rw [show u-J-c+π^2/(3*J) = (u-J-c+(J-2)*v/12)+(π^2/(3*J)-(J-2)*v/12) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (h.trans h2) h1).trans
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

#print axioms circle
#print axioms size
#print axioms displacement
#print axioms correction
#print axioms close
end
end Periodic.MatchedScale

