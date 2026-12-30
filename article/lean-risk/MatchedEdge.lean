import MatchedCell
namespace Periodic.MatchedEdge
noncomputable section
open Real Periodic.MatchedCell Periodic.CriticalLog
set_option maxHeartbeats 1500000
variable {v z r : ℝ}

theorem window (hv : 0 < v) (hz : 4/5 ≤ z) (hr : z ≤ 23/10) :
    -(1/2) ≤ log ((z^2+v)/(1+v)) ∧ log ((z^2+v)/(1+v)) ≤ 13/5 := by
  have hp : 0 < (z^2+v)/(1+v) := by positivity
  have lo : (4/5:ℝ)^2 ≤ (z^2+v)/(1+v) := by
    rw [le_div_iff₀ (by positivity : 0 < 1+v)]
    nlinarith
  have hi : (z^2+v)/(1+v) ≤ (23/10:ℝ)^2 := by
    rw [div_le_iff₀ (by positivity : 0 < 1+v)]
    nlinarith
  have a := log_le_log (by norm_num) lo
  have b := log_le_log hp hi
  rw [log_pow] at a b
  push_cast at a b
  constructor <;> linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/5),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 23/10)]

theorem correction (hv : 0 < v) (hz : 4/5 ≤ z) :
    -v ≤ log ((z^2+v)/(1+v))-2*log z ∧
    log ((z^2+v)/(1+v))-2*log z ≤ (25/16)*v := by
  have hp : 0 < z := by linarith
  have h : z^2+v = z^2*(1+v/z^2) := by field_simp
  have hq : v/z^2 ≤ 25/16*v := by
    rw [div_le_iff₀ (by positivity : 0 < z^2)]
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hz 2) hv.le]
  have ha := log_nonneg (le_add_of_nonneg_right (by positivity : 0 ≤ v/z^2))
  have hb := log_nonneg (le_add_of_nonneg_right hv.le)
  have hl := log_le_sub_one_of_pos (by positivity : 0 < 1+v)
  have hu := log_le_sub_one_of_pos (by positivity : 0 < 1+v/z^2)
  rw [log_div (by positivity) (by positivity), h, log_mul (by positivity) (by positivity),log_pow]
  push_cast
  constructor <;> linarith

theorem D_delta (hz : 4/5 ≤ z) (h : z ≤ r) :
    0 ≤ D z-D r ∧ D z-D r ≤ 35/8*(r-z) := by
  have hp : 0 < z := by linarith
  have hq := hp.trans_le h
  have hr := hz.trans h
  have hm : 16/25 ≤ z*r := by nlinarith
  have ha : 2/z - 2/r ≤ 25/8*(r-z) := by
    rw [show 2/z - 2/r = 2*(r-z)/(z*r) by field_simp]
    rw [div_le_iff₀ (by positivity : 0 < z*r)]
    linarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h)]
  have hb : log r-log z ≤ 5/4*(r-z) := by
    rw [← log_div hq.ne' hp.ne']
    apply le_trans (log_le_sub_one_of_pos (by positivity))
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr h)]
  unfold D
  rw [abs_of_pos hp,abs_of_pos hq]
  constructor <;> linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hp h,
    log_le_log hp h]

theorem B_delta (hz : 4/5 ≤ z) (h : z ≤ r) (hr : r ≤ 23/10) :
    |B z-B r| ≤ (r-z)/4 := by
  unfold B
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 6-z-r by linarith)]

#print axioms window
#print axioms correction
#print axioms D_delta
#print axioms B_delta
end
end Periodic.MatchedEdge
