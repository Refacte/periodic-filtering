import CriticalAtanh
import Mathlib.Data.Int.Log
namespace Periodic.CriticalNormalize
open CriticalMagnitudes CriticalAtanh
noncomputable section
set_option maxHeartbeats 1000000
variable {q x y : ℝ} {M : ℕ}

/-- The exponent here is the negative of the shift used in the program. -/
def exponent (q : ℝ) : ℤ := Int.log 2 q

def normalized (q : ℝ) : ℝ := q / (2:ℝ)^(exponent q)

def logValue (q : ℝ) (P : ℕ) : ℝ :=
  approx (normalized q) P + (exponent q : ℝ)*approx 2 P

theorem limits (hq : 0 < q) : 1 ≤ normalized q ∧ normalized q < 2 := by
  have h1 : (2:ℝ)^exponent q ≤ q := by
    simpa [exponent] using Int.zpow_log_le_self (by decide : 1 < 2) hq
  have h2 : q < (2:ℝ)^(exponent q+1) := by
    simpa [exponent] using Int.lt_zpow_succ_log_self (by decide : 1 < 2) q
  rw [zpow_add₀ (by norm_num), zpow_one, mul_comm] at h2
  exact ⟨(one_le_div (by positivity)).mpr h1, (div_lt_iff₀ (by positivity)).mpr h2⟩

theorem unique (q : ℝ) (n : ℤ) (hl : 1 ≤ q / (2:ℝ)^n) (hu : q / (2:ℝ)^n < 2) :
    exponent q = n := by
  have hp : 0 < (2:ℝ)^n := by positivity
  have hn := (one_le_div hp).mp hl
  have hm : q < (2:ℝ)^(n+1) := by
    rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
    exact (div_lt_iff₀ hp).mp hu
  have h : n ≤ exponent q := by
    unfold exponent
    have h := Int.log_mono_right (b := 2) hp hn
    rw [show Int.log 2 ((2:ℝ)^n) = n by
      simpa using Int.log_zpow (R := ℝ) (by decide : 1 < 2) n] at h
    exact h
  have h' := (one_le_div (by positivity : 0 < (2:ℝ)^exponent q)).mp
    (limits (hp.trans_le hn)).1
  have h'' := (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).lt_iff_lt.mp (h'.trans_lt hm)
  omega

theorem range_bound (hx : Band M x) (hy : Band M y) :
    1/10 ≤ |x|/|y| ∧ |x|/|y| ≤ 10 := by
  have hm : (0:ℝ) < M := by
    by_contra! h
    linarith [hx.1, mul_nonpos_of_nonpos_of_nonneg h (abs_nonneg x)]
  have hp := abs_pos.mpr (CriticalVariation.nonzero hy)
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> apply (mul_le_mul_iff_right₀ hm).mp <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem shift (hl : 1/10 ≤ q) (hu : q ≤ 10) : |(exponent q:ℝ)| ≤ 4 := by
  have h1 : (2:ℝ)^(-4:ℤ) ≤ q := by norm_num; linarith
  have h2 : q ≤ (2:ℝ)^(4:ℤ) := by norm_num; linarith
  have h3 := Int.log_mono_right (b := 2) (by positivity) h1
  have h4 := Int.log_mono_right (b := 2) (by linarith) h2
  have h5 (n : ℤ) : Int.log 2 ((2:ℝ)^n) = n := by
    simpa using Int.log_zpow (R := ℝ) (by decide : 1 < 2) n
  rw [h5] at h3 h4
  unfold exponent
  exact abs_le.mpr ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩

theorem error (hl : 1/10 ≤ q) (hu : q ≤ 10) (P : ℕ) :
    |logValue q P - Real.log q| ≤ 5*((P:ℝ)+1)*(1/2^P) := by
  have hp : 0 < q := by linarith
  obtain ⟨ha,hb⟩ := limits hp
  have he : Real.log q = Real.log (normalized q) + (exponent q : ℝ)*Real.log 2 := by
    unfold normalized
    rw [Real.log_div hp.ne' (by positivity), Real.log_zpow, sub_add_cancel]
  unfold logValue
  rw [he, add_sub_add_comm, ← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have h := mul_le_mul (shift hl hu)
    (log_error (by norm_num : (1:ℝ) ≤ 2) le_rfl P) (abs_nonneg _) (by norm_num)
  linarith only [h, log_error ha hb.le P]

#print axioms limits
#print axioms unique
#print axioms range_bound
#print axioms shift
#print axioms error
end
end Periodic.CriticalNormalize

