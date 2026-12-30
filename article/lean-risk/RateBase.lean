import Mathlib.Analysis.SpecialFunctions.Log.Base
import PoleScale
namespace Periodic.RateBase
noncomputable section
open Real
set_option maxHeartbeats 2000000

/-- k counts blocks backwards. The last block is k=0. -/
def level (M : ℝ) : ℕ → ℝ
  | 0 => M
  | k+1 => 16*level M k + 32*√(level M k)

def shift (M : ℝ) : ℕ → ℝ
  | 0 => M/8
  | k+1 => 4*level M k + 4*√(level M k)

def after (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => level M k

variable {M x : ℝ}

theorem large (h : 4096 ≤ M) (k : ℕ) : M ≤ level M k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [level]
    linarith only [ih,h,sqrt_nonneg (level M k)]

theorem floor (h : 4096 ≤ M) (k : ℕ) : 4096 ≤ level M k := h.trans (large h k)

theorem ratios (h : 4096 ≤ M) (k : ℕ) :
    16*level M k ≤ level M (k+1) ∧ level M (k+1) ≤ 17*level M k := by
  have a := floor h k
  have b := sq_sqrt (show 0 ≤ level M k by linarith)
  have c := sqrt_nonneg (level M k)
  rw [level]
  constructor
  · linarith
  · nlinarith [sq_nonneg (√(level M k) - 32)]

theorem ordered (h : 4096 ≤ M) : Monotone (level M) := by
  apply monotone_nat_of_le_succ
  intro n
  linarith only [floor h n,(ratios h n).1]

/-- A direct affine invariant bypasses the infinite-product estimate. -/
theorem radix (h : 4096 ≤ M) (k : ℕ) :
    √(level M k)+2 ≤ (√M+2)*4^k := by
  induction k with
  | zero => simp [level]
  | succ k ih =>
    have a := floor h k
    have b := sq_sqrt (show 0 ≤ level M k by linarith)
    have c : √(level M (k+1)) ≤ 4*√(level M k)+4 := by
      rw [level]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    rw [pow_succ]
    linarith only [ih,c]

theorem size (h : 4096 ≤ M) (k : ℕ) :
    2*level M k ≤ M/4*16^(k+1) := by
  have hu := sq_sqrt (show 0 ≤ M by linarith)
  have hl := sq_sqrt (show 0 ≤ level M k by linarith [floor h k])
  have h1 : (√M+2)^2 ≤ 2*M := by nlinarith [sq_nonneg (√M - 4)]
  have h2 : √(level M k) ≤ (√M+2)*4^k := by linarith [radix h k]
  have h3 := pow_le_pow_left₀ (sqrt_nonneg _) h2 2
  rw [mul_pow,← pow_mul,mul_comm k 2,pow_mul,show (4:ℝ)^2 = 16 by norm_num] at h3
  rw [pow_succ]
  linarith only [hl,h3,mul_le_mul_of_nonneg_right h1 (show 0 ≤ (16:ℝ)^k by positivity)]

theorem lower (h : 4096 ≤ x) : 64 ≤ √x := by
  nlinarith [sqrt_nonneg x,sq_sqrt (show 0 ≤ x by linarith)]

#print axioms large
#print axioms floor
#print axioms ratios
#print axioms ordered
#print axioms radix
#print axioms size
#print axioms lower
end
end Periodic.RateBase
