import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Filter119.Cutoff
-- Normalized powers of the current site telescope without bounding a huge product.
theorem weighted (a : ℕ → ℝ) (p j m : ℕ) (hj : 0 < j) (hm : j ≤ m)
    (ha : ∀ i, j ≤ i → i < m → a i * (i : ℝ)^p ≤ a (i+1) * (↑(i+1 : ℕ) : ℝ)^p) :
    a j ≤ a m * ((m : ℝ)/(j : ℝ))^p := by
  have h : a j * (j : ℝ)^p ≤ a m * (m : ℝ)^p := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact (ih (fun i hi h' => ha i hi (Nat.lt_succ_of_lt h'))).trans
        (ha k hk (Nat.lt_succ_self k))
  rw [div_pow, ← mul_div_assoc]
  exact (le_div_iff₀ (by positivity : 0 < (j : ℝ)^p)).mpr h

theorem transport (a : ℕ → ℝ) (p K j m : ℕ) (hj : 0 < j) (hm : j ≤ m)
    (hn : ∀ i, 0 ≤ a i)
    (ha : ∀ i, j ≤ i → i < m →
      a i ≤ (1 + (p:ℝ)/i) * (1 + 1/(i:ℝ))^K * a (i+1)) :
    a j ≤ a m * ((m : ℝ)/(j : ℝ))^(p+K) := by
  apply weighted a (p+K) j m hj hm
  intro i hi h'
  have hp : 0 < (i:ℝ) := by exact_mod_cast (lt_of_lt_of_le hj hi)
  have hpow : 1 + (p:ℝ)/i ≤ (1 + 1/(i:ℝ))^p := by
    have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(i:ℝ) by
      have : 0 ≤ 1/(i:ℝ) := by positivity
      linarith) p
    simpa [div_eq_mul_inv] using hh
  have hh := (ha i hi h').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (by positivity)) (hn (i+1)))
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (i:ℝ)^(p+K))).trans ?_
  rw [← pow_add, mul_comm _ (a (i+1)), mul_assoc, ← mul_pow, add_mul, one_mul,
      div_mul_cancel₀ _ hp.ne', Nat.cast_add, Nat.cast_one]

#print axioms weighted
#print axioms transport
end Filter119.Cutoff
