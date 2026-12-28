import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Filter116.Alias

-- x is the signed residual, with positive direction favorable.
theorem adverse (x y T B K : ℝ) (ht : 0 ≤ T) (hk : 0 ≤ K)
    (budget : x^2 ≤ B^2) (halias : (y-x)^2 ≤ K^2 * (B^2-x^2))
    (bad : x ≤ -T) : y ≤ -T + K * Real.sqrt (B^2-T^2) := by
  have h : T^2 ≤ x^2 := by nlinarith
  have p : y-x ≤ K * Real.sqrt (B^2-T^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ B^2-T^2)]
    exact halias.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  linarith

theorem safe (x y T B K : ℝ) (ht : 0 ≤ T) (hk : 0 ≤ K)
    (budget : x^2 ≤ B^2) (halias : (y-x)^2 ≤ K^2 * (B^2-x^2))
    (slack : -T + K * Real.sqrt (B^2-T^2) < y) :
    -T < x := by
  by_contra! h
  exact (not_lt_of_ge (adverse x y T B K ht hk budget halias h)) slack

theorem coordinate (x T B : ℝ) (h : x^2 ≤ B^2)
    (hb : 0 ≤ B) (ht : B < T) : -T < x := by
  nlinarith

theorem sign_order (x : ℕ → ℝ) (h0 : x 229 ≤ 0)
    (ht : ∀ n ≥ 230, 0 < x n) :
    (∀ n ≥ 230, 0 < x n) ∧ ∀ a : ℕ, (∀ n ≥ a, 0 < x n) → 230 ≤ a := by
  refine ⟨ht, ?_⟩
  intro a h
  by_contra h1
  exact (not_lt_of_ge h0) (h 229 (by omega))

theorem centered_loss (s c d t : ℝ)
    (h1 : d ≤ s-c) (h2 : d*t ≤ c) : d*(1+t) ≤ s := by
  linarith

theorem hidden (N j : ℕ) (hn : N > 225) (hj : j < 225) :
    (N+j)%N < 225 := by
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j < N)]
  exact hj

#print axioms adverse
#print axioms safe
#print axioms coordinate
#print axioms sign_order
#print axioms centered_loss
#print axioms hidden
end Filter116.Alias
