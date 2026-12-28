import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Filter119.Triangular

theorem trap (l u a b v : ℝ) (ha : a < 1)
    (hl : l ≤ a*l+b) (hu : a*u+b ≤ u) (hv : v = a*v+b) : l ≤ v ∧ v ≤ u := by
  constructor
  · by_contra! h
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr h)]
  · by_contra! h
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr h)]

-- At order zero a nonlinear scalar fixed point is already isolated.
-- Each positive slot depends affinely on itself and otherwise on the lower slots.
theorem enclose (N : ℕ) (l u a x : ℕ → ℝ) (b : ℕ → (ℕ → ℝ) → ℝ)
    (h0 : l 0 ≤ x 0 ∧ x 0 ≤ u 0)
    (hs : ∀ i, 0 < i → i ≤ N → a i < 1)
    (hx : ∀ i, 0 < i → i ≤ N → x i = a i * x i + b i x)
    (hb : ∀ i, 0 < i → i ≤ N → ∀ z, (∀ k < i, l k ≤ z k ∧ z k ≤ u k) →
      l i ≤ a i * l i + b i z ∧ a i * u i + b i z ≤ u i) :
    ∀ i ≤ N, l i ≤ x i ∧ x i ≤ u i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hz : i = 0
    · subst i
      exact h0
    have hp := Nat.pos_of_ne_zero hz
    have he := hb i hp hi x (fun k hk => ih k hk (le_trans hk.le hi))
    exact trap _ _ _ _ _ (hs i hp hi) he.1 he.2 (hx i hp hi)

#print axioms trap
#print axioms enclose
end Filter119.Triangular
