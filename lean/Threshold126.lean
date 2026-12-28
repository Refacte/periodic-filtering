import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Filter126.Threshold

theorem price (a b t C h e z : ℝ)
    (hz : -a-(b-a)*t ≤ z) (he : -e ≤ h)
    (hc : a+(b-a)*t < C-e) : 0 < C+h+z := by linarith

theorem atom (a b t x y : ℝ)
    (hu : x ≤ a) (hy : x+y ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    x+t*y ≤ a+(b-a)*t := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hy ht]

theorem exact_budget (a b t R : ℝ) (ha : 0 ≤ a) (hb : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∀ x y : ℝ, 0 ≤ x → x ≤ a → 0 ≤ y → x+y ≤ b → x+t*y ≤ R) ↔
      a+(b-a)*t ≤ R := by
  constructor
  · intro h
    have hh := h a (b-a) ha le_rfl (sub_nonneg.mpr hb) (by linarith)
    linarith
  · intro h x y _ hu _ hy
    exact (atom a b t x y hu hy ht ht').trans h

theorem recurrence (k : ℕ) (t C : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ C)
    (h : (k+1 : ℝ)*t ≤ k) :
    (k+1 : ℝ)*(C*t^(k+1)) ≤ k*(C*t^k) := by
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ C*t^k by positivity)]

#print axioms price
#print axioms atom
#print axioms exact_budget
#print axioms recurrence
end Filter126.Threshold
