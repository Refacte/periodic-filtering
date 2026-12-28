import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Filter125.Jet

theorem quotient (m : ℝ) (hm : 1000 ≤ m) :
    0 ≤ m^2/((m-11)*(m-13))-1 ∧
    m^2/((m-11)*(m-13))-1 ≤ 26/m := by
  have hp : 0 < (m-11)*(m-13) := mul_pos (by linarith) (by linarith)
  constructor
  · rw [sub_nonneg, le_div_iff₀ hp]
    nlinarith
  · have hm' : 0 < m := by linarith
    rw [sub_le_iff_le_add,div_le_iff₀ hp,add_mul,div_mul_eq_mul_div,
        ← sub_le_iff_le_add, le_div_iff₀ hm']
    nlinarith [mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ m-1000 by linarith)]

theorem asymptotic (m u A : ℝ) (hm : 1000 ≤ m)
    (ha : 5340 < A) (hb : A < 5342)
    (he : |m^2*u + 2*A*(m^2/((m-11)*(m-13)))| ≤ 90000000/m) :
    |m^2*u+2*A| ≤ 100000000/m := by
  obtain ⟨h₀,h₁⟩ := quotient m hm
  have hi : 0 < 1/m := one_div_pos.mpr (by linarith)
  rw [div_eq_mul_one_div 90000000 m] at he
  rw [div_eq_mul_one_div 100000000 m]
  rw [show 26/m = 26*(1/m) by ring] at h₁
  apply abs_le.mpr
  constructor <;> nlinarith [(abs_le.mp he).1,(abs_le.mp he).2,
    mul_nonneg (show 0 ≤ A by linarith) h₀,
    mul_le_mul h₁ hb.le (by linarith) (by positivity)]

theorem strict_bounds (m u A : ℝ) (hm : 10000000000 ≤ m)
    (ha : 5340.947 < A) (hb : A < 5340.949)
    (he : |m^2*u+2*A| ≤ 100000000/m) :
    -10682 < m^2*u ∧ m^2*u < -10681 := by
  have h : 100000000/m ≤ 0.01 := by
    rw [div_le_iff₀ (by linarith : 0 < m)]
    linarith
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

theorem normalized (u w z a : ℝ) (hu : 0 ≤ u)
    (ha : |w-a| ≤ z*u) : |w*(2*u+u^2)-a*(2*u+u^2)| ≤ z*(2*u^2+u^3) := by
  rw [← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ 2*u+u^2 by positivity)]
  calc
    _ ≤ z*u*(2*u+u^2) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by ring

#print axioms quotient
#print axioms asymptotic
#print axioms strict_bounds
#print axioms normalized
end Filter125.Jet
