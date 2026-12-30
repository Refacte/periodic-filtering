import EscapeContinuity
namespace Periodic.EscapeHorizon
noncomputable section
open Real Periodic.EscapeOrbit Periodic.EscapeLimit Periodic.EscapeContinuity
set_option maxHeartbeats 1000000
variable {z t : ℝ} {s : ℕ}

/-- Slow escape through every step whose squared index times the parameter is at most one. -/
theorem slow (hz : 0 ≤ z) (hs : (s:ℝ)^2*z ≤ 1) : yval z s ≤ 1+s*z := by
  induction s with
  | zero => simp [yval]
  | succ s ih =>
    rw [Nat.cast_succ] at hs ⊢
    have hh : (s:ℝ)^2*z ≤ 1 := by
      exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by linarith : (s:ℝ) ≤ s+1) 2) hz) hs
    have hy := pow_le_pow_left₀ (positive hz s).1 (ih hh) 2
    rw [yval, f]
    nlinarith only [hy, mul_le_mul_of_nonneg_right hh hz]

theorem slow_bound (hz : 0 ≤ z) (hs : 0 < s) (h : (s:ℝ)^2*z ≤ 1) :
    (2:ℝ)^s * G z ≤ log 5 := by
  have ho : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hsq : (s:ℝ) ≤ (s:ℝ)^2 := by nlinarith
  have hc : (s:ℝ)*z ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hsq hz) h
  have hlog := log_nonpos (by have := ypos hz hs; positivity : 0 ≤ yval z s/2)
    (by linarith [slow hz h])
  have hratio : log (1+(1+z)/(yval z s)^2) ≤ log 5 :=
    log_le_log (by positivity) (by linarith [err_ratio hz hs])
  linarith [(bounds hz hs).2]

theorem lower (hz : 0 ≤ z) (hs : 0 < s) (h : log 5 < (2:ℝ)^s * G z) :
    1/(s:ℝ)^2 < z := by
  rw [div_lt_iff₀ (by positivity : 0 < (s:ℝ)^2), mul_comm]
  exact lt_of_not_ge fun hh => h.not_ge (slow_bound hz hs hh)

theorem horizon (hz : 0 ≤ z) (ht : G z = t) (hs : 0 < s) (h : 16 ≤ (2:ℝ)^s*t) :
    1/((s:ℝ)+2)^2 ≤ z := by
  have hl : log 5 < (2:ℝ)^s*G z := by
    rw [ht]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  apply le_trans _ (lower hz hs hl).le
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem first_step (hz : 0 ≤ z) : yval z 1 / 2 = (1+z)/4 ∧
    yval z 1 / 2 * (1+(1+z)/(yval z 1)^2) = (z+5)/4 := by
  have hy : yval z 1 = (1+z)/2 := by simp [yval, f]
  rw [hy]
  constructor
  · ring
  · have : 0 < 1+z := by positivity
    field_simp
    ring

theorem large (hz : 0 ≤ z) (ht : G z = t) :
    1+z ≤ 4*exp (2*t) ∧ 4*exp (2*t) ≤ z+5 := by
  obtain ⟨a,b⟩ := bounds hz (by decide : 0 < 1)
  rw [pow_one, ht] at a b
  obtain ⟨c,d⟩ := first_step hz
  have hp := ypos hz (by decide : 0 < 1)
  have hl := exp_le_exp.mpr (sub_nonneg.mp a)
  rw [exp_log (by positivity), c] at hl
  have hu := exp_le_exp.mpr (sub_le_iff_le_add'.mp b)
  rw [← log_mul (by positivity) (by positivity), exp_log (by positivity), d] at hu
  constructor <;> linarith

#print axioms slow
#print axioms slow_bound
#print axioms lower
#print axioms horizon
#print axioms first_step
#print axioms large
end
end Periodic.EscapeHorizon
