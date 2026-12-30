import MatchedFirst
namespace Periodic.MatchedLogEdge
noncomputable section
open Real Periodic.MatchedCell Periodic.MatchedGrowth
set_option maxHeartbeats 1400000
variable {v u : ℝ}

theorem loggain (hu : 0 ≤ u) : 0 ≤ arctan u + u*log (1+u^2)/3 - u := by
  let f : ℝ → ℝ := fun z => arctan z + z*log (1+z^2)/3 - z
  have h := rising (f := f) hu (by
    intro z _
    have hd := hasDerivAt_id' z
    have hl := (((hd.pow 2).const_add 1).log (by dsimp; positivity))
    have ha : HasDerivAt f ((log (1+z^2) - (1-(1+z^2)⁻¹))/3) z := by
      convert ((hasDerivAt_arctan z).add ((hd.mul hl).div_const 3)).sub hd using 1
      norm_num
      field_simp
      ring
    exact ⟨_,ha,div_nonneg (sub_nonneg.mpr (one_sub_inv_le_log_of_pos (by positivity)))
      (by norm_num)⟩)
  rw [show f 0 = 0 by simp [f]] at h
  exact h

theorem sharp (hv : 0 < v) (hu : v ≤ 1/2) :
    23/100 < E v (-1) ∧ 1-log 2-log (1+v)/6 ≤ E v (-1) := by
  have h := loggain (sqrt_nonneg v)
  rw [sq_sqrt hv.le] at h
  have h2 := mul_nonneg (show 0 ≤ 2/√v by positivity) h
  rw [mul_sub,mul_add,show 2/√v*(√v*log (1+v)/3)=2*log (1+v)/3 by field_simp,
    div_mul_cancel₀ _ (by positivity)] at h2
  have hl : L v (-1) = log (1+v)-2*log 2 := by
    unfold L
    rw [show ((2+ -1:ℝ)^2+v)/4 = (1+v)/2^2 by ring,
      log_div (by positivity) (by positivity), log_pow]
    push_cast
    rfl
  have hz : (1+v)^8 ≤ (2:ℝ)^5 :=
    (pow_le_pow_left₀ (by positivity) (show 1+v ≤ 3/2 by linarith) 8).trans (by norm_num)
  have he := log_le_log (by positivity) hz
  rw [log_pow, log_pow] at he
  push_cast at he
  rw [E,hl,show (2:ℝ)+ -1 = 1 by norm_num,div_one]
  constructor <;> linarith [log_two_lt_d9]

#print axioms loggain
#print axioms sharp
end
end Periodic.MatchedLogEdge
