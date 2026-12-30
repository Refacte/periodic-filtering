import LogBound
namespace Periodic.LowerTurn
noncomputable section
open LogStrip
set_option maxHeartbeats 1800000

def pulse (a : ℝ) := 2*a-a^2

theorem pulseLog {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    pulse x ≤ pulse y ∧ gap (pulse x) (pulse y) ≤ gap x y := by
  have hy0 := hx.trans_le hxy
  have u : 0 < 2-x := by linarith
  have v : 0 < 2-y := by linarith
  have g : pulse x ≤ pulse y := by
    unfold pulse
    linarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2-(x+y) by linarith)]
  have j (z : ℝ) : pulse z = z*(2-z) := by unfold pulse; ring
  have a : 0 < pulse x := by rw [j]; exact mul_pos hx u
  refine ⟨g, ?_⟩
  unfold gap
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log a g)),
    abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx hxy)),
    j x,j y,Real.log_mul hx.ne' u.ne',Real.log_mul hy0.ne' v.ne']
  linarith [Real.log_le_log v (show 2-y ≤ 2-x by linarith)]

theorem gapSquare {a b : ℝ} : gap (a^2) (b^2) = 2 * gap a b := by
  unfold gap
  rw [Real.log_pow,Real.log_pow,← mul_sub,abs_mul]
  norm_num

theorem lowerFree {a b e f p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : 0 < e) (hf : 0 < f) (b1 : b ≤ 1) (f1 : f ≤ 1)
    (pa : p=a^2) (qb : q=b^2) (ae : e^2=2*a-a^2) (bf : f^2=2*b-b^2)
    (step : p ≤ q) :
    2*e-e^2 ≤ 2*f-f^2 ∧ gap (2*e-e^2) (2*f-f^2) ≤ (1/4)*gap p q := by
  have ab : a ≤ b := by nlinarith
  obtain ⟨g,r⟩ := pulseLog ha ab b1
  change e^2 = pulse a at ae
  change f^2 = pulse b at bf
  rw [← ae,← bf] at g
  rw [← ae,← bf,gapSquare] at r
  have ef : e ≤ f := by nlinarith
  obtain ⟨le,t⟩ := pulseLog he ef f1
  refine ⟨le, ?_⟩
  change gap (pulse e) (pulse f) ≤ _
  rw [pa,qb,gapSquare]
  linarith

#print axioms pulseLog
#print axioms gapSquare
#print axioms lowerFree
end
end Periodic.LowerTurn
