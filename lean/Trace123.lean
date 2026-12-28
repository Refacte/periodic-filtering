import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Filter123.Trace

theorem serialization (s t b v r u E P H : ℝ)
    (hw : |b-s| + P ≤ r) (hg : |s-t| + r - u ≤ H)
    (he : |v-b| ≤ E) (hp : H+E ≤ P) : |v-t| ≤ u := by
  linarith [abs_sub_le v b t, abs_sub_le b s t]

theorem slack : (2:ℝ)/10^1261 + 1.38/10^1108 < 1/10^1107 := by
  have h : (2:ℝ)/10^1261 ≤ 2/10^1108 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 1108 ≤ 1261))
  refine lt_of_le_of_lt (add_le_add_left h _) ?_
  rw [← add_div, show (10:ℝ)^1108 = 10^1107 * 10 from pow_succ _ _]
  field_simp
  norm_num

theorem split (x : ℕ → ℝ) (n : ℕ) (hn : ∀ k ≥ n, 0 < x k)
    (hmin : ∀ l, (∀ k ≥ l, 0 < x k) → n ≤ l)
    (hp : x 229 < 0) (hb : ∀ k, 230 ≤ k → k ≤ 247 → 0 < x k) :
    n = 230 ∨ 249 ≤ n := by
  have hl : 229 < n := lt_of_not_ge fun he => (hn 229 he).not_ge hp.le
  by_cases h : 249 ≤ n
  · exact Or.inr h
  left
  exact le_antisymm (hmin 230 fun k hk => by
    by_cases hu : k ≤ 247
    · exact hb k hk hu
    exact hn _ (by omega)) (by omega)

theorem onset (x : ℕ → ℝ) (hp : x 229 < 0)
    (hb : ∀ k, 230 ≤ k → k ≤ 247 → 0 < x k)
    (ht : ∀ k ≥ 248, 0 < x k) :
    (∀ k ≥ 230, 0 < x k) ∧ (∀ l, (∀ k ≥ l, 0 < x k) → 230 ≤ l) := by
  constructor
  · intro k hk
    by_cases hu : k ≤ 247
    · exact hb k hk hu
    exact ht k (by omega)
  · intro l hl
    by_contra! hu
    exact hp.not_ge (hl 229 (by omega)).le

#print axioms serialization
#print axioms slack
#print axioms split
#print axioms onset
end Filter123.Trace
