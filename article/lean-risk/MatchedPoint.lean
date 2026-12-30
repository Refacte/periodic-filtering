import MatchedFirst
namespace Periodic.MatchedPoint
noncomputable section
open Real Periodic.MatchedCell
set_option maxHeartbeats 1200000
variable {v z Z : ℝ}

theorem upper (hv : 0 < v) (hz : 1 ≤ z) (hu : z ≤ 7/4) :
    H v z ≤ 5-z := by
  have hp : 0 < z := by linarith
  have h := (MatchedAtan.scaled hv (show (0:ℝ)<1 by norm_num)).1
  rw [div_one,div_one] at h
  have hl : 0 ≤ log ((z^2+v)/(1+v)) := log_nonneg
    ((le_div_iff₀ (by positivity)).mpr (by nlinarith))
  have hc : 2/z ≤ 3-z := (div_le_iff₀ hp).mpr (by nlinarith)
  unfold H
  rw [mul_add]
  linarith [(MatchedAtan.scaled hv hp).1]

theorem cubic {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    2*a-a^3/3 ≤ 2*b-b^3/3 := by
  have hr : 0 ≤ 6-a^2-b^2-a*b := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) hr]

theorem lower (hv : 0 < v) (hu : v ≤ 1/2) (hz : 1 ≤ z) (hZ : z ≤ Z) :
    103/60 + (2*(1/Z)-(1/Z)^3/3) - (Z-1) ≤ H v z := by
  have hp : 0 < z := by linarith
  have hP : 0 < Z := by linarith
  have hl : log ((z^2+v)/(1+v)) ≤ 2*(Z-1) := by
    have he : (z^2+v)/(1+v) ≤ z^2 := (div_le_iff₀ (by positivity)).mpr (by
      nlinarith [mul_nonneg hv.le (show 0 ≤ z^2-1 by nlinarith)])
    have hh := log_le_log (by positivity) he
    rw [log_pow] at hh
    push_cast at hh
    linarith [log_le_sub_one_of_pos hp]
  have hc := cubic (show 0 ≤ 1/Z by positivity)
    (one_div_le_one_div_of_le hp hZ) ((div_le_iff₀ hp).mpr (by linarith))
  have hb : 103/60 ≤ 2/√v*arctan (√v) := by
    nlinarith [MatchedFirst.gain hv hu,sq_nonneg (v-1/2)]
  have hs := (MatchedAtan.scaled hv hp).2
  have ht := mul_le_mul_of_nonneg_right hu (show 0 ≤ (1/z)^3 by positivity)
  unfold H
  rw [mul_add]
  rw [show 2/z = 2*(1/z) by ring] at hs
  linarith

#print axioms upper
#print axioms cubic
#print axioms lower
end
end Periodic.MatchedPoint
