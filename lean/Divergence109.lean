import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace Filter109.Divergence109
set_option maxHeartbeats 2000000

theorem ratioGrowth (a : ℕ → ℝ) (N : ℕ) (ha : 0 < a N)
    (step : ∀ n ≥ N, 2*a n ≤ a (n+1)) (n : ℕ) (hn : N ≤ n) :
    ((n:ℝ)+1-N)*a N ≤ a n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have he : (N:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith [step n hn]

theorem factorialEscapes (r M : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ n ≥ N, M < (n.factorial:ℝ)*r^n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/r)
  let a : ℕ → ℝ := fun n => (n.factorial:ℝ)*r^n
  have ha : ∀ n, 0 < a n := by
    intro n
    dsimp [a]
    positivity
  have step : ∀ n ≥ k, 2*a n ≤ a (n+1) := by
    intro n hn
    have h : (k:ℝ) ≤ n := by exact_mod_cast hn
    have hw : 2 ≤ ((n:ℝ)+1)*r := by
      apply (div_le_iff₀ hr).mp
      linarith
    have e : a (n+1) = ((n:ℝ)+1)*r*a n := by
      dsimp [a]
      rw [Nat.factorial_succ,pow_succ]
      push_cast
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hw (ha n).le
  obtain ⟨j,hj⟩ := exists_nat_gt (M/a k)
  refine ⟨k+j, fun n hn => ?_⟩
  have he : (k:ℝ)+j ≤ n := by exact_mod_cast hn
  have hu : M < ((n:ℝ)+1-k)*a k := (div_lt_iff₀ (ha k)).mp (by linarith)
  exact hu.trans_le (ratioGrowth a k (ha k) step n (by omega))

theorem shiftFactorial (k : ℕ) (h : 1 ≤ k) :
    ((k-1).factorial:ℝ) * k = k.factorial := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one,Nat.factorial_succ]
  push_cast
  ring

theorem noGeometricMajorant (b : ℕ → ℝ) (T : ℝ) (ht : 0 < T)
    (witness : ∀ N : ℕ, ∃ k ≥ N, (k.factorial:ℝ) < (k:ℝ)*T^k*b (k+1))
    (C R : ℝ) (hr : 0 < R) :
    ¬ (∀ n, b n ≤ C*R^n) := by
  intro major
  obtain ⟨N,hN⟩ := factorialEscapes (1/(T*R)) (C*R*(T*R)) (by positivity)
  obtain ⟨k,hk,hw⟩ := witness (N+1)
  have hj : 1 ≤ k := by omega
  have he := hN (k-1) (by omega)
  rw [one_div,inv_pow,← div_eq_mul_inv] at he
  have hq := (lt_div_iff₀ (by positivity : 0 < (T*R)^(k-1))).mp he
  rw [mul_assoc (C*R),← pow_succ',Nat.sub_add_cancel hj,mul_pow] at hq
  have hp : 0 < (k:ℝ) := by exact_mod_cast hj
  have hb := mul_le_mul_of_nonneg_left (major (k+1)) (show 0 ≤ (k:ℝ)*T^k by positivity)
  have hv := mul_lt_mul_of_pos_right hq hp
  rw [shiftFactorial k hj] at hv
  rw [pow_succ] at hb
  linarith

#print axioms ratioGrowth
#print axioms factorialEscapes
#print axioms shiftFactorial
#print axioms noGeometricMajorant

end Filter109.Divergence109
end
