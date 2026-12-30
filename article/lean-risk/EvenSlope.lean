import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Periodic.EvenSlope
noncomputable section
open Real Set
set_option maxHeartbeats 2000000

/- Translate the target knot to zero.  Convexity of log p and the
preceding one-step ratio provide local bounds independent of the
largest exponential rate. -/
variable {p : ℝ → ℝ} {L : ℝ} (hp : ∀ t, 0 < p t)
    (hc : ConvexOn ℝ (Ici (-1 : ℝ)) (fun t => log (p t)))
    (h : log (p (-1)) ≤ log (p 0) + L)
include hp hc h

theorem back {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    p (-a) ≤ exp (L*a)*p 0 := by
  have u := hc.2 (self_mem_Ici) (show (0:ℝ) ∈ Ici (-1:ℝ) by simp)
    ha (sub_nonneg.mpr ha') (by ring)
  simp only [smul_eq_mul,mul_neg,mul_one,mul_zero,add_zero] at u
  apply (log_le_log_iff (hp _) (mul_pos (exp_pos _) (hp _))).mp
  rw [log_mul (exp_pos _).ne' (hp _).ne',log_exp]
  linarith only [u,mul_le_mul_of_nonneg_left h ha]

theorem forward {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    exp (-(L*(v-u)))*p u ≤ p v := by
  rcases hv.eq_or_lt with rfl|g
  · simp
  have r (t : ℝ) (ht : 0<t) :
      -L ≤ (log (p t)-log (p 0))/(t-0) := by
    have b := hc.slope_mono_adjacent self_mem_Ici
      (show t ∈ Ici (-1:ℝ) from show -1 ≤ t by linarith)
      (show (-1:ℝ)<0 by norm_num) ht
    simp only [sub_neg_eq_add,zero_add,div_one] at b
    exact le_trans (by linarith only [h]) b
  have f : -L ≤ (log (p v)-log (p u))/(v-u) := by
    rcases hu.eq_or_lt with rfl|d
    · exact r v g
    exact le_trans (r u d) (hc.slope_mono_adjacent
      (show (0:ℝ) ∈ Ici (-1:ℝ) by simp)
      (show v ∈ Ici (-1:ℝ) from show -1 ≤ v by linarith) d g)
  apply (log_le_log_iff (mul_pos (exp_pos _) (hp _)) (hp _)).mp
  rw [log_mul (exp_pos _).ne' (hp _).ne',log_exp]
  linarith only [(le_div_iff₀ (sub_pos.mpr g)).mp f]

#print axioms back
#print axioms forward
end
end Periodic.EvenSlope
