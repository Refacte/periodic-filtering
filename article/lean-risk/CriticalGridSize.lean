import CriticalReverse
namespace Periodic.CriticalGridSize
noncomputable section
open Periodic.EscapeExp
set_option maxHeartbeats 1000000
variable {d P M : ℕ} {t : ℝ}

def k (P : ℕ) := (P-1).size

theorem k_bound (P : ℕ) : P ≤ 2^(k P) := by
  unfold k
  have := Nat.lt_size_self (P-1)
  omega

theorem alpha (ht : 1 ≤ t) (P : ℕ) : (P:ℝ) ≤ 2^(k P)*t :=
  le_trans (by exact_mod_cast k_bound P : (P:ℝ) ≤ 2^(k P))
    (le_mul_of_one_le_right (by positivity) ht)

theorem bits (M : ℕ) : M.size ≤ M := Nat.size_le.mpr Nat.lt_two_pow_self

theorem exponential (hM : 32 ≤ M) : 8*M < 2^(M-12) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [show M+1-12 = M-12+1 by omega, pow_succ]
    omega

theorem steps (hM : 32 ≤ M) (hd : d ≤ M) (hP : P = d+6*M.size+24) :
    k P+12 ≤ M := by
  have hp : P ≤ 8*M := by have := bits M; omega
  have hk : k P ≤ M-12 := Nat.size_le.mpr (by have := exponential hM; omega)
  omega

theorem logarithmic (hP : P = d+6*M.size+24) :
    2*(M:ℝ)*mesh P ≤ 1 := by
  have he : 2*M ≤ 2^P := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : M.size+1 ≤ P)
    rw [pow_succ] at h
    have := Nat.lt_size_self M
    omega
  unfold mesh
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : (0:ℝ) < 2^P),one_mul]
  exact_mod_cast he

theorem schedule (hM : M = 32*((d+9)/2)) (hP : P = d+6*M.size+24) :
    7 ≤ P ∧ 32 ≤ M ∧ k P + 12 ≤ M ∧ 2*(M:ℝ)*mesh P ≤ 1 :=
  ⟨by omega, by omega, steps (by omega) (by omega) hP, logarithmic hP⟩

#print axioms k_bound
#print axioms alpha
#print axioms bits
#print axioms exponential
#print axioms steps
#print axioms logarithmic
#print axioms schedule
end
end Periodic.CriticalGridSize
