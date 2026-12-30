import MatchedOrigin
import MatchedJet
namespace Periodic.MatchedEnergy
noncomputable section
open Real Set Periodic.MatchedCell Periodic.MatchedGrowth
set_option maxHeartbeats 1500000
variable {v x : ℝ}

theorem denominator (hx : -1 ≤ x) : 1 ≤ (2+x)^2 := by
  nlinarith [sq_nonneg (1+x)]

theorem coarse (hv : 0 < v) (hx : -1 ≤ x) :
    0 ≤ E v x ∧ E v x ≤ v/24+x^2/2 := by
  have h := quadratic (c := 1) (f := E v) hx (by
    intro z hz
    refine ⟨1/((2+z)^2+v), ?_, by positivity, ?_⟩
    · rw [← mul_div_assoc,mul_one]
      exact MatchedJet.energy hv hz
    · rw [div_le_iff₀ (by positivity : 0 < (2+z)^2+v)]
      linarith [denominator hz])
  obtain ⟨a,b,_⟩ := MatchedOrigin.sharp hv
  constructor <;> linarith [h.1,h.2]

theorem energy_error (hv : 0 < v) (hx : -1 ≤ x) :
    0 ≤ CriticalLog.E x + v/24 - E v x ∧
    CriticalLog.E x + v/24 - E v x ≤ v*x^2/2+v^2/160 := by
  have h := quadratic (c := v) (f := fun z => CriticalLog.E z - E v z) hx (by
    intro z hz
    refine ⟨_,MatchedJet.difference hv hz,by positivity,?_⟩
    have hd := denominator hz
    have he := one_le_mul_of_one_le_of_one_le hd (by linarith : 1 ≤ (2+z)^2+v)
    exact div_le_self hv.le he)
  have he : CriticalLog.E 0 = 0 := by norm_num [CriticalLog.E]
  simp only [he] at h
  obtain ⟨_,a,b⟩ := MatchedOrigin.sharp hv
  constructor <;> linarith [h.1,h.2]

theorem log_lower (hv : 0 < v) (hx : -1 ≤ x) : x - x^2/2 ≤ L v x := by
  have h := quadratic (c := 1) (f := fun z => z-2*log (1+z/2)) hx (by
    intro z hz
    have hp : 0 < 2+z := by linarith
    exact ⟨_,MatchedJet.loggap hz,by positivity,div_le_self zero_le_one (by linarith)⟩)
  have hx0 : 0 < 1+x/2 := by linarith
  have hl : (1+x/2)^2 ≤ ((2+x)^2+v)/4 := by linarith
  have hb := log_le_log (by positivity) hl
  rw [log_pow] at hb
  push_cast at hb
  norm_num at h
  unfold L
  linarith [h.2]

theorem log_upper (hv : 0 < v) (x : ℝ) : L v x ≤ x + x^2/4 + v/4 := by
  unfold L
  linarith [log_le_sub_one_of_pos (by positivity : 0 < ((2+x)^2+v)/4)]

theorem log_error (hv : 0 < v) (hx : -1 ≤ x) : |L v x - x| ≤ x^2/2 + v/4 := by
  rw [abs_le]
  constructor <;> nlinarith [log_lower hv hx,log_upper hv x]

#print axioms denominator
#print axioms coarse
#print axioms energy_error
#print axioms log_lower
#print axioms log_upper
#print axioms log_error
end
end Periodic.MatchedEnergy
