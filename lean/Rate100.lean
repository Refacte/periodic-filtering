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
namespace Filter100.Rate100
set_option maxHeartbeats 1600000

theorem chordLog (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1) :
    d * Real.log 2 ≤ Real.log (1+d) := by
  have a := Real.log_le_sub_one_of_pos (by positivity : 0 < 1/(1+d))
  have b := Real.log_le_sub_one_of_pos (by positivity : 0 < 2/(1+d))
  rw [Real.log_div (by norm_num) (by positivity), Real.log_one] at a
  rw [Real.log_div (by norm_num) (by positivity)] at b
  have h : (1-d)*(1/(1+d)-1)+d*(2/(1+d)-1) = 0 := by
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hd'),
    mul_le_mul_of_nonneg_left b hd.le]

theorem dyadicLog (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1) :
    max d (20*d/(7*(2+d))) * Real.log 2 ≤ Real.log (1+d) := by
  have h : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [max_mul_of_nonneg _ _ h]
  apply max_le (chordLog d hd hd')
  calc
    _ ≤ 20*d/(7*(2+d)) * (7/10) := by
      exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
    _ = 2*d/(d+2) := by field_simp; ring
    _ ≤ _ := Real.le_log_one_add_of_nonneg hd.le

theorem betaBounds (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1) :
    let B := max d (20*d/(7*(2+d)))
    0 < B ∧ B ≤ 1 ∧ B ≤ 10*d/7 := by
  dsimp
  refine ⟨lt_of_lt_of_le hd (le_max_left _ _), max_le hd' ?_, max_le (by linarith) ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 7*(2+d))).2
    linarith
  · apply (div_le_iff₀ (by positivity : 0 < 7*(2+d))).2
    nlinarith [sq_nonneg d]

theorem dyadicPower (d B : ℝ) (hd : 0 < d) (m n : ℕ)
    (hb : B * Real.log 2 ≤ Real.log (1+d)) (h : (m:ℝ) ≤ 2*n*B) :
    (2:ℝ)^m ≤ ((1+d)^2)^n := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_right h (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ (n:ℝ) by positivity)]

theorem ceilBounds (N L k d B : ℝ)
    (hn : 0 ≤ N) (hl : 12 ≤ L) (hk : 0 ≤ k) (hu : 3*k ≤ L)
    (hb : B ≤ 1) (hbd : B ≤ 10*d/7)
    (hnl : L+3*k ≤ 2*N*B) (hnu : 2*N*B ≤ L+3*k+2*B) :
    3 ≤ N*d ∧ N*B ≤ L+1 := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left hbd hn]
  · linarith

theorem dyadicCut (d B A : ℝ) (L k n : ℕ) (hb : 0 < B)
    (hn : 0 < (n:ℝ)) (hd : 0 < d)
    (hlog : B*Real.log 2 ≤ Real.log (1+d))
    (hc : A^2 / B^3 < 2^L)
    (h1 : (L:ℝ)+3*k ≤ 2*n*B) (h2 : (n:ℝ)*B ≤ 2^k) :
    A^2*(n:ℝ)^3 < ((1+d)^2)^n := by
  have left := (div_lt_iff₀ (by positivity : 0 < B^3)).mp hc
  calc
    _ < (2:ℝ)^L*B^3*(n:ℝ)^3 := mul_lt_mul_of_pos_right left (by positivity)
    _ = (2:ℝ)^L*((n:ℝ)*B)^3 := by ring
    _ ≤ (2:ℝ)^L*((2:ℝ)^k)^3 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 3) (by positivity)
    _ = (2:ℝ)^(L+3*k) := by rw [pow_add, Nat.mul_comm 3 k, pow_mul]
    _ ≤ _ := dyadicPower d B hd _ n hlog (by push_cast; exact h1)

theorem rateStep (n d : ℝ) (hn : 1 ≤ n) (hd : 3 ≤ n*d) :
    (n+1)^3 ≤ n^3*(1+d)^2 := by
  have h1 : n+1 ≤ n*(1+d) := by nlinarith
  have h2 : (n+1)^2 ≤ n^2*(1+d) := by
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ n by linarith)]
  calc
    _ = (n+1)*(n+1)^2 := by ring
    _ ≤ n*(1+d)*(n^2*(1+d)) := mul_le_mul h1 h2 (sq_nonneg _) (by linarith)
    _ = _ := by ring

theorem persists (n : ℕ) (d A : ℝ)
    (hn : 1 ≤ (n:ℝ)) (hd : 3 ≤ (n:ℝ)*d)
    (h : A^2*(n:ℝ)^3 < ((1+d)^2)^n) (k : ℕ) :
    A^2*((n:ℝ)+k)^3 < ((1+d)^2)^(n+k) := by
  have dpos : 0 < d := by by_contra! h'; nlinarith
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ ((1+d)^2) (n+k)]
    push_cast
    rw [← add_assoc]
    have hm := rateStep ((n:ℝ)+k) d (by linarith [(show 0 ≤ (k:ℝ) by positivity)])
      (by nlinarith [show 0 ≤ (k:ℝ) by positivity])
    have h₂ := mul_le_mul_of_nonneg_left hm (sq_nonneg A)
    linarith [mul_lt_mul_of_pos_right ih (show 0 < (1+d)^2 by positivity)]

theorem fastTail (d A : ℝ) (L k n : ℕ) (hd : 0 < d) (hd' : d ≤ 1)
    (hl : 12 ≤ (L:ℝ)) (hk : 3*(k:ℝ) ≤ L) (hk' : (L:ℝ)+1 ≤ 2^k)
    (B : ℝ) (hb : B = max d (20*d/(7*(2+d))))
    (hc : A^2 / B^3 < 2^L)
    (h1 : (L:ℝ)+3*k ≤ 2*n*B) (h2 : 2*n*B ≤ (L:ℝ)+3*k+2*B)
    (j : ℕ) :
    A^2*((n:ℝ)+j)^3 < ((1+d)^2)^(n+j) := by
  subst B
  obtain ⟨hpos, hu, hbd⟩ := betaBounds d hd hd'
  have hn : 0 ≤ (n:ℝ) := by positivity
  obtain ⟨hnd, hub⟩ := ceilBounds n L k d _ hn hl (by positivity) hk hu hbd h1 h2
  have hn' : 1 ≤ (n:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hd' hn]
  have hp := dyadicCut d _ A L k n hpos (by linarith) hd (dyadicLog d hd hd')
    hc h1 (le_trans hub hk')
  exact persists n d A hn' hnd hp j

#print axioms chordLog
#print axioms dyadicLog
#print axioms betaBounds
#print axioms dyadicPower
#print axioms ceilBounds
#print axioms dyadicCut
#print axioms rateStep
#print axioms persists
#print axioms fastTail

end Filter100.Rate100
end
