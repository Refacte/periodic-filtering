import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
noncomputable section
open Finset
namespace Filter111.Parity
set_option maxHeartbeats 2000000

theorem crossMode (s c d z w p : ℂ) (hs : s^2 = 1) (hw : z*w=1) :
    (-Complex.I*p*s*c*z)*(s*d*w) = -Complex.I*p*c*d := by
  calc
    _ = (-Complex.I*p*c*d)*(s^2)*(z*w) := by ring
    _ = _ := by rw [hs,hw]; ring

theorem probeMean (μ r u v w : ℂ) (hr : μ + u - r + v + w = 0) :
    ‖μ-r‖ ≤ ‖u‖+‖v‖+‖w‖ := by
  rw [show μ-r = -(u+v+w) by linear_combination hr, norm_neg]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

theorem evenSplit (a b K L err : ℝ) (ha : |a-K| ≤ err)
    (hb : |b+L| ≤ err) :
    |(a+b)/2 - (K-L)/2| ≤ err ∧ |(a-b)/2 - (K+L)/2| ≤ err := by
  rw [abs_le] at ha hb
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem character (n : ℕ) : ((-1 : ℝ)^n)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

theorem eventualAlternation (B : ℕ → ℝ) (A K L C : ℝ)
    (ha : 0 < A) (hk : 0 ≤ K) (hL : K < L)
    (N : ℕ) (bound : ∀ k ≥ N,
      |(k:ℝ)*A^k*B (k+1)/(k.factorial:ℝ) - (K-(-1:ℝ)^k*L)| ≤ C/(k:ℝ)) :
    ∃ M : ℕ, ∀ n ≥ M, 0 < (-1:ℝ)^n*B n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (C/(L-K))
  refine ⟨m+N+2, ?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have he : (m:ℝ) ≤ k := by exact_mod_cast (by omega : m ≤ k)
  have hs : C / (k:ℝ) < L-K := by
    rw [div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hL)).mp (hm.trans_le he)
  have h := abs_lt.mp ((bound k (by omega)).trans_lt hs)
  have hc := character k
  have hw : (-1:ℝ)^k = 1 ∨ (-1:ℝ)^k = -1 := by
    exact eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith)
  rw [pow_succ]
  rcases hw with e|e
  · rw [e] at h ⊢
    have ht : (k:ℝ)*A^k*B (k+1)/(k.factorial:ℝ) < 0 := by linarith
    have hu : B (k+1) < 0 := by
      by_contra! hup
      exact (not_lt_of_ge (by positivity)) ht
    linarith
  · rw [e] at h ⊢
    have ht : 0 < (k:ℝ)*A^k*B (k+1)/(k.factorial:ℝ) := by linarith
    have hu : 0 < B (k+1) := by
      by_contra! hup
      have hz : (k:ℝ)*A^k*B (k+1)/(k.factorial:ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hup)
          (by positivity)
      exact (not_lt_of_ge hz) ht
    linarith

#print axioms crossMode
#print axioms probeMean
#print axioms evenSplit
#print axioms character
#print axioms eventualAlternation
end Filter111.Parity
end
