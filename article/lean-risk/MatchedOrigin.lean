import MatchedGrowth
namespace Periodic.MatchedOrigin
noncomputable section
open Real Set Periodic.MatchedCell Periodic.MatchedGrowth
set_option maxHeartbeats 1500000
variable {v u : ℝ}

def N (u : ℝ) := arctan u + u * log (1+u^2)/2 - u

theorem derivative (u : ℝ) : HasDerivAt N (log (1+u^2)/2) u := by
  have hd := hasDerivAt_id' u
  have hl := (((hd.pow 2).const_add 1).log (by dsimp; positivity))
  convert ((hasDerivAt_arctan u).add ((hd.mul hl).div_const 2)).sub hd using 1
  norm_num
  field_simp
  ring

theorem positive (hu : 0 ≤ u) : 0 ≤ N u := by
  have h := rising (f := N) hu (by
    intro z _
    exact ⟨_,derivative z,div_nonneg (log_nonneg (by nlinarith [sq_nonneg z])) (by norm_num)⟩)
  simpa [show N 0 = 0 by simp [N]] using h

theorem log_bound (t : ℝ) : 0 ≤ t^2 - log (1+t^2) ∧ t^2 - log (1+t^2) ≤ t^4 := by
  have hp : 0 < 1+t^2 := by positivity
  have hl := one_sub_inv_le_log_of_pos hp
  have hh : t^2 - (1-(1+t^2)⁻¹) ≤ t^4 := by
    field_simp
    nlinarith [pow_nonneg (sq_nonneg t) 3]
  constructor <;> linarith [log_le_sub_one_of_pos hp]

theorem remainder (hu : 0 ≤ u) : 0 ≤ u^3/6 - N u ∧ u^3/6 - N u ≤ u^5/10 := by
  let g : ℝ → ℝ := fun z => z^3/6 - N z
  have h := growth (f := g) (c := 1/2) (n := 4) hu (by
    intro z _
    have hd : HasDerivAt g ((z^2-log (1+z^2))/2) z := by
      convert ((((hasDerivAt_id' z).pow 3).div_const 6).sub (derivative z)) using 1
      norm_num
      ring
    obtain ⟨a,b⟩ := log_bound z
    exact ⟨_,hd,by linarith,by linarith⟩)
  have h0 : g 0 = 0 := by simp [g,N]
  rw [h0,sub_zero] at h
  norm_num [g] at h
  constructor <;> linarith [h.1,h.2]

theorem identity (hv : 0 < v) : N (√v/2) = (√v/2)*E v 0 := by
  have hh : 1+(√v/2)^2 = ((2+0)^2+v)/4 := by
    rw [div_pow, sq_sqrt hv.le]
    ring
  unfold N E L
  rw [hh, add_zero]
  field_simp

/-- The constant 1/160 improves the 1/32 required at the origin. -/
theorem sharp (hv : 0 < v) : 0 ≤ E v 0 ∧ 0 ≤ v/24-E v 0 ∧ v/24-E v 0 ≤ v^2/160 := by
  have hp : 0 < √v/2 := by positivity
  obtain ⟨a,b⟩ := remainder hp.le
  have c := positive hp.le
  rw [identity hv] at a b c
  have h3 : (√v/2)^3/6 = √v/2*(v/24) := by
    rw [div_pow,show (√v)^3 = (√v)^2*√v by ring,sq_sqrt hv.le]
    ring
  have h5 : (√v/2)^5/10 = √v/2*(v^2/160) := by
    rw [div_pow,show (√v)^5 = ((√v)^2)^2*√v by ring,sq_sqrt hv.le]
    ring
  rw [h3] at a b
  rw [h5] at b
  exact ⟨nonneg_of_mul_nonneg_right c hp,sub_nonneg.mpr ((mul_le_mul_iff_right₀ hp).mp
    (sub_nonneg.mp a)),(mul_le_mul_iff_right₀ hp).mp (by linarith)⟩

#print axioms derivative
#print axioms positive
#print axioms log_bound
#print axioms remainder
#print axioms identity
#print axioms sharp
end
end Periodic.MatchedOrigin
