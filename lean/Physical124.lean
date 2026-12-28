import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Filter124.Physical

theorem next_term (m b : ℝ) (hm : 13 < m) :
    b/(m-11)-b/(m-13) = -2*b/((m-11)*(m-13)) := by
  have h1 : 0 < m-11 := by linarith
  have h2 : 0 < m-13 := by linarith
  field_simp
  ring

theorem differenced (z w a b m R : ℝ) (hm : 26 ≤ m) (hr : 0 ≤ R)
    (hb : |b| ≤ R) (hz : |z-a-b/(m-11)| ≤ R/m^2)
    (hw : |w-a-b/(m-13)| ≤ R/(m-2)^2) :
    |z-w| ≤ 13*R/m^2 := by
  have hn : 0 < m-13 := by linarith
  have hd : 0 < (m-11)*(m-13) := mul_pos (by linarith) hn
  have hl : |b/(m-11)-b/(m-13)| ≤ 8*R/m^2 := by
    rw [next_term m b (by linarith), abs_div,abs_of_pos hd,abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [div_le_div_iff₀ hd (by positivity)]
    have h : m^2 ≤ 4*((m-11)*(m-13)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg m),mul_le_mul_of_nonneg_left h hr]
  have h2 : 0 < m-2 := by linarith
  have hu : R/(m-2)^2 ≤ 4*R/m^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show m^2 ≤ 4*(m-2)^2 by nlinarith) hr]
  have hs : 13*R/m^2 = R/m^2 + 4*R/m^2 + 8*R/m^2 := by ring
  rw [hs]
  exact abs_le.mpr (by
    have he := abs_le.mp hz
    have hf := abs_le.mp (hw.trans hu)
    have hg := abs_le.mp hl
    constructor <;> linarith)

theorem finite (v : ℕ → ℝ) (n : ℕ)
    (ht : ∀ m ≥ n, |v m| < 1) :
    (∀ m ≥ 245, -407 ≤ v m) ↔ (∀ m ≥ 245, m < n → -407 ≤ v m) := by
  constructor
  · exact fun h m hm _ => h m hm
  · intro h m hm
    rcases lt_or_ge m n with hn|hn
    · exact h m hm hn
    · linarith [(abs_lt.mp (ht m hn)).1]

theorem onset (x : ℕ → ℝ) (n : ℕ) (hn : ∀ k ≥ n, 0 < x k)
    (hmin : ∀ l, (∀ k ≥ l, 0 < x k) → n ≤ l)
    (hp : x 229 < 0) (hb : ∀ k, 230 ≤ k → k ≤ 250 → 0 < x k) :
    n = 230 ∨ 252 ≤ n := by
  have hl : 229 < n := lt_of_not_ge fun he => (hn 229 he).not_ge hp.le
  by_cases h : 252 ≤ n
  · exact Or.inr h
  left
  exact le_antisymm (hmin 230 fun k hk => by
    by_cases hu : k ≤ 250
    · exact hb k hk hu
    exact hn _ (by omega)) (by omega)

#print axioms next_term
#print axioms differenced
#print axioms finite
#print axioms onset
end Filter124.Physical
