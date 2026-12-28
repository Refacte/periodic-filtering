import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
noncomputable section
namespace Filter111.Slit
set_option maxHeartbeats 1800000

-- Entire part of E_{n+1}(x) after extracting the E_1(x) multiple.
def reg (x b : ℂ) : ℕ → ℂ
| 0 => 0
| n+1 => (b - x*reg x b n) / ((n:ℂ)+1)

def logFactor (x : ℂ) (n : ℕ) : ℂ := (-x)^n / (n.factorial:ℂ)

theorem logStep (x : ℂ) (n : ℕ) :
    logFactor x (n+1) = (-x*logFactor x n)/((n:ℂ)+1) := by
  unfold logFactor
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  rw [div_mul_eq_div_div_swap]
  ring

theorem exponentialIntegral (x b : ℂ) (E : ℕ → ℂ)
    (h : ∀ n, E (n+1) = (b - x*E n)/((n:ℂ)+1)) (n : ℕ) :
    E n = reg x b n + logFactor x n * E 0 := by
  induction n with
  | zero => simp [reg,logFactor]
  | succ n ih =>
    rw [h, ih, reg, logStep]
    ring

theorem logAtZero (n : ℕ) : logFactor 0 (n+1) = 0 := by
  simp [logFactor]

-- Integral across a slit bounded by the first moment of the exponentially decaying kernel.
theorem moment (k : ℕ) (hk : 2 ≤ k) :
    1/((k:ℝ)-1) - 1/(k:ℝ) ≤ 2/(k:ℝ)^2 := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hu : 0 < (k:ℝ)-1 := by linarith
  have hp : 0 < (k:ℝ) := by linarith
  field_simp
  linarith

theorem twoCuts (k : ℕ) (hk : 2 ≤ k) (K L a C : ℝ) (hp : 0 ≤ C)
    (bound : |a - (K-(-1:ℝ)^k*L)/(k:ℝ)| ≤
      C * (1/((k:ℝ)-1) - 1/(k:ℝ))) :
    |(k:ℝ)*a-(K-(-1:ℝ)^k*L)| ≤ (2*C)/(k:ℝ) := by
  have hu : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have e := bound.trans (mul_le_mul_of_nonneg_left (moment k hk) hp)
  have e' := mul_le_mul_of_nonneg_left e hu.le
  rw [← abs_of_pos hu, ← abs_mul] at e'
  rw [abs_of_pos hu, show (k:ℝ)*(a-(K-(-1:ℝ)^k*L)/(k:ℝ)) =
    k*a-(K-(-1:ℝ)^k*L) by field_simp] at e'
  convert e' using 1
  field_simp

#print axioms logStep
#print axioms exponentialIntegral
#print axioms logAtZero
#print axioms moment
#print axioms twoCuts
end Filter111.Slit
end

