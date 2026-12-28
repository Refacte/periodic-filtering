import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Crossover113
-- Diagnostic sufficient condition. The physical residual bound is open.
theorem conditional (B F G : ℕ → ℝ)
    (gp : ∀ n ≥ 233, 0 < G n)
    (low : F 233 / G 233 < 730 / 1000)
    (high : 174 / 100 < F 234 / G 234)
    (grow : ∀ n ≥ 234, F n / G n ≤ F (n+1) / G (n+1))
    (residual : ∀ n ≥ 233, |(-1:ℝ)^n * B n - (F n - G n)| ≤
       3/20 * (F n + G n)) :
    (-1:ℝ)^233 * B 233 < 0 ∧
    (∀ n ≥ 234, 0 < (-1:ℝ)^n * B n) ∧
    (∀ m : ℕ, (∀ n ≥ m, 0 < (-1:ℝ)^n * B n) → 234 ≤ m) := by
  have h0 := gp 233 le_rfl
  have h1 := (div_lt_iff₀ h0).mp low
  have h2 := (abs_le.mp (residual 233 le_rfl)).2
  have he : (-1:ℝ)^233 * B 233 < 0 := by linarith only [h0,h1,h2]
  refine ⟨he, ?_, ?_⟩
  · intro n hn
    have h3 : 174/100 < F n / G n := by
      induction n,hn using Nat.le_induction with
      | base => exact high
      | succ j hj ih => exact lt_of_lt_of_le ih (grow j hj)
    have ge : 233 ≤ n := by omega
    have h4 := gp n ge
    have h5 := (lt_div_iff₀ h4).mp h3
    have h6 := (abs_le.mp (residual n ge)).1
    linarith only [h4,h5,h6]
  · intro m h
    by_contra hs
    exact (not_lt_of_ge he.le) (h 233 (by omega))
#print axioms conditional
end Crossover113
