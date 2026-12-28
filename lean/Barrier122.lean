import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Filter122.Barrier

-- Compare decreasing spatial error envelopes after the moving norm changes.
theorem slack (j u : ℝ) (hj : 2450 ≤ j)
    (hu : u ≤ 1 / (1+42/j)) :
    u ≤ 1-10/j := by
  have hp : 0 < j := by linarith
  refine hu.trans ?_
  rw [div_le_iff₀ (by positivity : 0 < 1 + 42 / j)]
  field_simp
  linarith

theorem excess (x y a b r g : ℝ) (hg : 0 ≤ g)
    (h : x ≤ g*y+r) (hb : g*b+r ≤ a) :
    max (x-a) 0 ≤ g*max (y-b) 0 := by
  apply max_le
  · linarith [mul_le_mul_of_nonneg_left (le_max_left (y-b) (0 : ℝ)) hg]
  · exact mul_nonneg hg (le_max_right _ _)

theorem transport (x b r g p : ℕ → ℝ)
    (hg : ∀ i, 0 ≤ g i)
    (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, p (i+1) = p i * g i)
    (h : ∀ i, x i ≤ g i * x (i+1)+r i)
    (hb : ∀ i, g i * b (i+1)+r i ≤ b i)
    (remote : ∀ e : ℝ, 0 < e → ∃ n, p n * max (x n-b n) 0 < e)
    (h0 : p 0 = 1) : x 0 ≤ b 0 := by
  have v : ∀ n, x 0-b 0 ≤ p n * max (x n-b n) 0 := by
    intro n
    induction n with
    | zero => rw [h0, one_mul]; exact le_max_left _ _
    | succ n ih =>
      rw [hr, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left
          (excess _ _ _ _ _ _ (hg n) (h n) (hb n)) (hp n))
  by_contra! hh
  obtain ⟨n,hn⟩ := remote _ (sub_pos.mpr hh)
  exact hn.not_ge (v n)

#print axioms slack
#print axioms excess
#print axioms transport
end Filter122.Barrier
