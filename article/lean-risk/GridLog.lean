import InverseDyadic
namespace Periodic.GridLog
noncomputable section
open Real
set_option maxHeartbeats 1200000
variable {a b v δ A B z : ℝ}

theorem contract (hb : 1+v ≤ b) (ha : b ≤ a) (hp : 0 < b)
    (hB : B^2 = 2*b-1-v) (hA : A^2 = 2*a-1-v) (hB' : 0 < B) :
    A*b ≤ a*B := by
  have ha' := hp.trans_le ha
  have u := mul_le_mul_of_nonneg_left hb ha'.le
  have t := mul_le_mul_of_nonneg_left (hb.trans ha) hp.le
  have g : 0 ≤ 2*a*b-(a+b)*(1+v) := by linarith only [u,t]
  have h : (A*b)^2 ≤ (a*B)^2 := by
    rw [mul_pow,mul_pow,hA,hB]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) g]
  exact le_of_sq_le_sq h (by positivity)

theorem rise (hp : 1 ≤ A) (hz : 0 < z) (h : z ≤ A+δ) (hd : 0 ≤ δ) :
    log z ≤ log A + δ := by
  have ha : 0 < A := by linarith
  have g : z/A ≤ 1+δ := (div_le_iff₀ ha).mpr (by nlinarith)
  have t := log_le_sub_one_of_pos (div_pos hz ha)
  rw [log_div hz.ne' ha.ne'] at t
  linarith

theorem step (hb : 1+v ≤ b) (ha : b ≤ a) (hp : 0 < b)
    (hB : B^2 = 2*b-1-v) (hA : A^2 = 2*a-1-v) (hB' : 1 ≤ B) (hA' : 0 ≤ A)
    (hz : A ≤ z) (hu : z ≤ A+δ) (hd : 0 ≤ δ) :
    B ≤ z ∧ log z - log B ≤ log a - log b + δ := by
  have hB0 : 0 < B := by linarith
  have hAB : B ≤ A := le_of_sq_le_sq (by linarith only [ha,hB,hA]) hA'
  have hA0 := hB0.trans_le hAB
  have hz0 := hA0.trans_le hz
  have ha0 := hp.trans_le ha
  have t := Real.log_le_log (mul_pos hA0 hp) (contract hb ha hp hB hA hB0)
  rw [log_mul hA0.ne' hp.ne',log_mul ha0.ne' hB0.ne'] at t
  exact ⟨hAB.trans hz,by linarith only [t,rise (hB'.trans hAB) hz0 hu hd]⟩

#print axioms contract
#print axioms rise
#print axioms step
end
end Periodic.GridLog
