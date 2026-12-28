import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Filter120.Bands

theorem consecutive {I M : Type*} [LinearOrder I] [LinearOrder M]
    (a b : I → M) (c : I)
    (hl : ∀ i j, i ≤ j → j ≤ c → a j ≤ a i)
    (hr : ∀ i j, c ≤ i → i ≤ j → a i ≤ a j)
    (hb : Monotone b)
    (i k j : I) (hik : i ≤ k) (hkj : k ≤ j) (s : M)
    (hi : a i ≤ s ∧ s ≤ b i) (hj : a j ≤ s ∧ s ≤ b j) :
    a k ≤ s ∧ s ≤ b k := by
  refine ⟨?_, hi.2.trans (hb hik)⟩
  rcases le_total k c with h|h
  · exact (hl i k hik h).trans hi.1
  · exact (hr k j h hkj).trans hj.1

theorem certify (v p e r : ℝ) (he : |v-p| ≤ e) :
    (e+r < p → r < v) ∧ (p < -(e+r) → v < -r) := by
  rw [abs_le] at he
  constructor <;> intro h <;> linarith
#print axioms consecutive
#print axioms certify
end Filter120.Bands
