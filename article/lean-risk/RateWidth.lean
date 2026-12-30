import RateTransfer
import RateLog
namespace Periodic.RateWidth
noncomputable section
open Real RateTransfer RateLog
set_option maxHeartbeats 2300000

def width (D : ℝ) : ℝ := logb 4 (bits (1/D))

variable {D : ℝ} {k : ℕ}

theorem one (hp : 0 < D) (hu : D ≤ 1/2) : 1 ≤ bits (1/D) := by
  have h2 : 2 ≤ 1/D := (le_div_iff₀ hp).mpr (by linarith)
  exact bits_one.symm.le.trans (RateLog.mono (by norm_num) h2)

theorem positive (hp : 0 < D) (hu : D ≤ 1/2) : 0 ≤ width D :=
  Real.logb_nonneg (by norm_num) (one hp hu)

theorem fromLog {x : ℝ} (hp : 0 < D) (hu : D ≤ 1/2) (hx : x ≤ width D) :
    D ≤ dy (-(4^x)) := by
  have hl := (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<4)
    (show 0 < bits (1/D) by linarith [one hp hu])).mp hx
  have ht := (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2)
    (show 0 < 1/D by positivity)).mp hl
  unfold dy
  rw [rpow_neg (by norm_num), ← one_div]
  exact (le_div_iff₀ (by positivity)).mpr (by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp ht)

theorem upper (hp : 0 < D) (hu : D ≤ 1/2)
    (hs : D < (1/400:ℝ)^(4^k)) : (↑(k+1:ℕ) : ℝ) ≤ width D := by
  have h : (1/400:ℝ)^(4^k) ≤ (1/16:ℝ)^(4^k) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have g := hs.trans_le h
  rw [one_div, inv_pow, ← one_div] at g
  have hr := (lt_div_iff₀ (by positivity)).mp g
  apply (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<4)
    (show 0 < bits (1/D) by linarith [one hp hu])).mpr
  apply (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (show 0 < 1/D by positivity)).mpr
  rw [Real.rpow_natCast, show (4:ℝ)^(k+1) = ↑(4^(k+1):ℕ) by push_cast; rfl, Real.rpow_natCast]
  rw [pow_succ,mul_comm (4^k) 4,pow_mul,show (2:ℝ)^4=16 by norm_num]
  exact (le_div_iff₀ hp).mpr (by rw [mul_comm];exact hr.le)

theorem count (hp : 0 < D) (hu : D ≤ 1/2)
    (g : k ≠ 0 → D < (1/400:ℝ)^(4^(k-1))) : (k:ℝ) ≤ width D := by
  cases k with
  | zero => simpa using positive hp hu
  | succ k => exact upper hp hu (g (Nat.succ_ne_zero _))

theorem halfExponent (k : ℕ) : (4:ℝ)^((3:ℝ)/2+k) = 8*4^k := by
  have h : (4:ℝ)^((3:ℝ)/2) = 8 := by
    rw [show (3:ℝ)/2 = 1/2+1 by norm_num,rpow_add (by norm_num),← sqrt_eq_rpow,
      rpow_one,show √(4:ℝ)=2 by nlinarith [sq_sqrt (show (0:ℝ) ≤ 4 by norm_num), sqrt_nonneg (4:ℝ)]]
    norm_num
  rw [rpow_add (by norm_num),h,rpow_natCast]

theorem doubleExponent (x : ℝ) (k : ℕ) :
    (4:ℝ)^(x+2*k) = (4:ℝ)^x*16^k := by
  have e : 2*(k:ℝ)=↑(2*k:ℕ) := by push_cast;ring
  rw [rpow_add (by norm_num),e,rpow_natCast,pow_mul]
  norm_num

#print axioms one
#print axioms positive
#print axioms fromLog
#print axioms upper
#print axioms count
#print axioms halfExponent
#print axioms doubleExponent
end
end Periodic.RateWidth
