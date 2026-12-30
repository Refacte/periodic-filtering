import CriticalNegative
import Mathlib.Data.Nat.Size
namespace Periodic.CriticalPrecision
noncomputable section
set_option maxHeartbeats 1000000
variable {m M P d : ℕ}

def order (d : ℕ) := (d+9)/2

def precision (d M : ℕ) := d+6*M.size+24

theorem count (hd : 4 ≤ d) (hm : m = order d) (hM : M = 32*m)
    (hP : P = precision d M) :
    6 ≤ m ∧ 192 ≤ M ∧ 4 ≤ P ∧ P < M := by
  have hh : M.size ≤ 5+m := by
    apply Nat.size_le.mpr
    rw [hM, pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self) (by norm_num : 0 < 32)
  unfold order at hm
  unfold precision at hP
  omega

theorem scale (hM : 1 ≤ M) (hP : P = precision d M) :
    (2:ℝ)^d * (M:ℝ)^3 * 2^24 ≤ 2^P := by
  have h : (M:ℝ) ≤ 2^M.size := by
    exact_mod_cast (Nat.size_le.mp (le_refl M.size)).le
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  rw [hP, precision, pow_add, pow_add, Nat.mul_comm 6, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_right₀ h1 (by norm_num : 3 ≤ 6)).trans (pow_le_pow_left₀ (by positivity) h _)

theorem mesh (hM : 1 ≤ M) (hP : P = precision d M) :
    12*(M:ℝ)^2*(1/(2:ℝ)^P) ≤ 1 := by
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have h2 : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have h3 := mul_le_mul (pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 3)) h2
    zero_le_one (by positivity)
  rw [← mul_div_assoc, div_le_one (by positivity)]
  linarith only [h3,scale hM hP, sq_nonneg (M:ℝ)]

theorem numerical (hM : 1 ≤ M) (hp : P < M) (hP : P = precision d M) :
    117*(M:ℝ)^3 * (1/(2:ℝ)^P) + 5*((P:ℝ)+1)*(1/2^P) ≤ (1/(2:ℝ)^d)/16 := by
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have h2 : (P:ℝ)+1 ≤ M := by exact_mod_cast hp
  have h3 := h2.trans (by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 3 by norm_num) :
    (M:ℝ) ≤ (M:ℝ)^3)
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 2^d by positivity)
  field_simp
  linarith only [h4, scale hM hP, show (0:ℝ) ≤ 2^d * (M:ℝ)^3 by positivity]

theorem tail (hm : m = order d) :
    3/2*m*(1/8:ℝ)^m ≤ (1/(2:ℝ)^d)/16 := by
  have h1 : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have h2 : (2:ℝ)^d * 2^8 ≤ 2^(2*m) := by
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold order at hm
    omega
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [show (8:ℝ) = 2^3 by norm_num, one_div, inv_pow, ← pow_mul]
  rw [← pow_add (2:ℝ) m (2*m)] at h3
  rw [show m+2*m = 3*m by omega] at h3
  field_simp
  linarith only [h3, show (0:ℝ) ≤ m * 2^d by positivity]

#print axioms count
#print axioms scale
#print axioms mesh
#print axioms numerical
#print axioms tail
end
end Periodic.CriticalPrecision

