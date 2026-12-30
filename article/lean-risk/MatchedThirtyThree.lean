import MatchedWindow
import MatchedScale
import MatchedHit
namespace Periodic.MatchedThirtyThree
noncomputable section
open Real
set_option maxHeartbeats 1200000
variable {v t : ℝ} {J : ℕ}

theorem equation_one (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hJ : 9 ≤ J)
    (he : EscapeLimit.G v = t/2^J) :
    (J:ℝ) < 2*π/√v ∧ 2*π/√v < (J:ℝ)+3 := by
  obtain ⟨hp,hu,j,hj,_,hz,hZ,hl,hr,hcase⟩ := MatchedHit.hit hv ht ht' hJ he
  exact MatchedWindow.window hp hu hj hz hZ hl hr hcase

theorem inverse (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hJ : 9 ≤ J)
    (he : EscapeLimit.G v = t/2^J) :
    4*π^2/((J:ℝ)+3)^2 < v ∧ v < 4*π^2/(J:ℝ)^2 := by
  have hp := (MatchedHit.hit hv ht ht' hJ he).1
  have h0 : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  obtain ⟨a,b⟩ := equation_one hv ht ht' hJ he
  have h := MatchedScale.circle hp
  have h1 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ a h0.le (by decide : (2:ℕ) ≠ 0)) hp
  have h2 := mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ b (by positivity) (by decide : (2:ℕ) ≠ 0)) hp
  rw [div_lt_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  constructor <;> linarith

#print axioms equation_one
#print axioms inverse
end
end Periodic.MatchedThirtyThree
