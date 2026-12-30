import Mathlib.Analysis.SpecialFunctions.Log.Base
import PoleScale
namespace Periodic.RateLog
noncomputable section
open Real
set_option maxHeartbeats 2400000

def bits (x : ℝ) := Real.logb 2 x

theorem half : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem bits_one : bits 2 = 1 := by
  simpa only [bits,rpow_one] using (logb_rpow (b:=2) (x:=1) (by norm_num) (by norm_num))

theorem power (n : ℕ) : bits ((2:ℝ)^n) = n := by
  unfold bits
  rw [Real.logb_pow,show Real.logb 2 2 = 1 from bits_one,mul_one]

theorem mono {x y : ℝ} (a : 0 < x) (b : x ≤ y) : bits x ≤ bits y :=
  logb_le_logb_of_le (by norm_num) a b

theorem tangent {x : ℝ} (h : 1 ≤ x) : bits x ≤ 2*(x-1) := by
  unfold bits logb
  apply (div_le_iff₀ (show 0 < log 2 by linarith [half])).mpr
  have h0 := log_le_sub_one_of_pos (show 0 < x by linarith)
  linarith only [h0,mul_le_mul_of_nonneg_left half (show 0 ≤ x-1 by linarith)]

theorem margin {x y : ℝ} (h : 4096 ≤ x) (hy : 0 < y) (ht : y ≤ 17*x) :
    10 * bits y + 64 < 4*√x := by
  have a : 64 ≤ √x := by nlinarith [sqrt_nonneg x,sq_sqrt (show 0 ≤ x by linarith)]
  let t := √x/64
  have ht' : 1 ≤ t := by unfold t; linarith
  have ha := tangent ht'
  have eq : y ≤ (2:ℝ)^17 * t^2 := by
    dsimp [t]
    nlinarith [sq_sqrt (show 0 ≤ x by linarith)]
  have m := mono hy eq
  have e : bits (2^17*t^2) = 17 + 2*bits t := by
    have v := power 17
    unfold bits at *
    rw [logb_mul (by norm_num) (pow_ne_zero 2 (show t ≠ 0 by linarith)),v,logb_pow]
    norm_num
  rw [e] at m
  unfold t at ha m
  linarith only [ha,m,a]

theorem seventeen {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : y ≤ 17*x) :
    bits y ≤ bits x+5 := by
  have h := mono hy (show y ≤ 2^5*x by linarith)
  unfold bits at h ⊢
  rw [logb_mul (by norm_num) hx.ne',show logb 2 ((2:ℝ)^5) = ↑(5:ℕ) from power 5] at h
  push_cast at h
  linarith

#print axioms half
#print axioms bits_one
#print axioms power
#print axioms mono
#print axioms tangent
#print axioms margin
#print axioms seventeen
end
end Periodic.RateLog
