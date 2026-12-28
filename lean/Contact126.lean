import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Filter126.Contact

theorem first_failure (x : ℕ → ℝ) (R : ℕ → ℝ) (a b : ℝ) (t : ℕ → ℝ)
    (hx : ∀ n, R n - (a+(b-a)*t n) < x n)
    (hc : ∀ n, a+(b-a)*t n ≤ R n) :
    ∀ n, 0 < x n := by
  intro n
  linarith [hx n, hc n]

theorem single_mode (x e : ℝ) :
    (∀ y z : ℝ, -e ≤ y → 0 ≤ z → 0 < x+y+z) ↔ e < x := by
  constructor
  · intro h
    linarith [h (-e) 0 le_rfl le_rfl]
  · intro h y z hy hz
    linarith

theorem terminal (a b u v x y : ℝ) 
    (hu : u ≤ v) (hx : -a ≤ x) (hy : -b ≤ y)
    (hp : 0 ≤ u) :
    -(a*(v-u)+b*u) ≤ x*(v-u)+y*u := by
  nlinarith [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hy hp]

theorem min_ratio (C D r : ℝ) (hD : 0 < D)
    (h : C ≤ D*r) : C/D ≤ r := by
  rw [div_le_iff₀ hD]
  linarith

#print axioms first_failure
#print axioms single_mode
#print axioms terminal
#print axioms min_ratio
end Filter126.Contact
