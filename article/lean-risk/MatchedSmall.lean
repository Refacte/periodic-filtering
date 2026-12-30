import MatchedOrbit
import EscapeBisection
import EscapeContinuity
import Mathlib.Analysis.Complex.ExponentialBounds
namespace Periodic.MatchedSmall
open MatchedOrbit EscapeOrbit EscapeLimit Real
noncomputable section
set_option maxHeartbeats 1300000
variable {v t : ℝ} {J s : ℕ}

theorem next_step {a b : ℝ} {i : ℕ} (h : a ≤ yval (1/10) i) (ha : 0 ≤ a)
    (hb : b ≤ f (1/10) a) : b ≤ yval (1/10) (i+1) := by
  rw [yval]
  unfold f at hb ⊢
  linarith only [hb, pow_le_pow_left₀ ha h 2]

/-- Eighteen steps with rational lower bounds certify the small-parameter
    range without assuming the coarse phase window. -/
theorem crossing : 5 ≤ yval (1/10) 18 := by
  have h0 : 0 ≤ yval (1/10) 0 := by simp [yval]
  have h1 : 0.5499 ≤ yval (1/10) 1 := next_step h0 (by norm_num) (by norm_num [f])
  have h2 : 0.7011 ≤ yval (1/10) 2 := next_step h1 (by norm_num) (by norm_num [f])
  have h3 : 0.7957 ≤ yval (1/10) 3 := next_step h2 (by norm_num) (by norm_num [f])
  have h4 : 0.8665 ≤ yval (1/10) 4 := next_step h3 (by norm_num) (by norm_num [f])
  have h5 : 0.9254 ≤ yval (1/10) 5 := next_step h4 (by norm_num) (by norm_num [f])
  have h6 : 0.9781 ≤ yval (1/10) 6 := next_step h5 (by norm_num) (by norm_num [f])
  have h7 : 1.0283 ≤ yval (1/10) 7 := next_step h6 (by norm_num) (by norm_num [f])
  have h8 : 1.0787 ≤ yval (1/10) 8 := next_step h7 (by norm_num) (by norm_num [f])
  have h9 : 1.1317 ≤ yval (1/10) 9 := next_step h8 (by norm_num) (by norm_num [f])
  have h10 : 1.1903 ≤ yval (1/10) 10 := next_step h9 (by norm_num) (by norm_num [f])
  have h11 : 1.2584 ≤ yval (1/10) 11 := next_step h10 (by norm_num) (by norm_num [f])
  have h12 : 1.3417 ≤ yval (1/10) 12 := next_step h11 (by norm_num) (by norm_num [f])
  have h13 : 1.45 ≤ yval (1/10) 13 := next_step h12 (by norm_num) (by norm_num [f])
  have h14 : 1.6012 ≤ yval (1/10) 14 := next_step h13 (by norm_num) (by norm_num [f])
  have h15 : 1.8319 ≤ yval (1/10) 15 := next_step h14 (by norm_num) (by norm_num [f])
  have h16 : 2.2279 ≤ yval (1/10) 16 := next_step h15 (by norm_num) (by norm_num [f])
  have h17 : 3.0317 ≤ yval (1/10) 17 := next_step h16 (by norm_num) (by norm_num [f])
  have h18 : 5.1456 ≤ yval (1/10) 18 := next_step h17 (by norm_num) (by norm_num [f])
  linarith only [h18]

theorem threshold : 2 < (2:ℝ)^20*G (1/10) := by
  have hb := (bounds (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num : 0 < (18:ℕ))).1
  have he := log_le_log (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ yval (1/10) 18 / 2 by linarith only [crossing])
  have hl : 1/2 < log 2 := by linarith [log_two_gt_d9]
  norm_num at hb ⊢
  linarith only [hb,he,hl]

theorem parameter (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hJ : 20 ≤ J)
    (he : G v = t/2^J) : 0 < v ∧ v ≤ 1/10 := by
  have h1 : 0 < G v := by rw [he]; exact div_pos (by linarith) (by positivity)
  have h2 := (eq_div_iff (by positivity : (2:ℝ)^J ≠ 0)).mp he
  constructor
  · exact hv.lt_of_ne (by rintro rfl; rw [EscapeContinuity.zero] at h1; linarith)
  · by_contra! h
    have h3 := mono (show 1/10 ∈ Set.Ici (0:ℝ) by norm_num)
      (Set.mem_Ici.mpr hv) h.le
    have h4 := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hJ) h3
      (EscapeContinuity.nonneg (by norm_num)) (by positivity)
    exact (not_lt_of_ge ht') (threshold.trans_le (by linarith only [h2,h4]))

theorem location (hv : 0 ≤ v) (hu : v ≤ 1/10) (ht : 1 ≤ t)
    (he : G v = t/2^(s+2)) : 4/5 ≤ x v s := by
  by_contra! h
  unfold x at h
  have h1 : yval v (s+1) ≤ 217/100 := by
    rw [yval, f]
    nlinarith [(positive hv s).1]
  have h2 : yval v (s+2) ≤ 3 := by
    rw [yval, f]
    nlinarith [(positive hv (s+1)).1]
  have ha := EscapeBisection.height hv (by omega : 0 < s+2)
  have hp := (positive hv (s+2)).1
  have hb := log_le_log (by positivity : 0 < yval v (s+2)/2 + 1)
    (show yval v (s+2)/2 + 1 ≤ 5/2 by linarith)
  have hc : log (5/2) < 1 :=
    (log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [exp_one_gt_d9])
  rw [he, mul_div_cancel₀ _ (by positivity)] at ha
  linarith only [ha,hb,hc,ht]

#print axioms next_step
#print axioms crossing
#print axioms threshold
#print axioms parameter
#print axioms location
end
end Periodic.MatchedSmall

