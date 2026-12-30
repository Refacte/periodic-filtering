import MatchedEnergy
import MatchedAtan
import Mathlib.Analysis.Complex.ExponentialBounds
namespace Periodic.MatchedFirst
noncomputable section
open Real Set Periodic.MatchedCell Periodic.MatchedGrowth
set_option maxHeartbeats 1600000
variable {v u x : ℝ}

theorem fifth (hu : 0 ≤ u) (hh : u^2 ≤ 1) :
    u-u^3/3+u^5/10 ≤ arctan u := by
  let f : ℝ → ℝ := fun t => arctan t - (t-t^3/3+t^5/10)
  have h := rising (f := f) hu (by
    intro z hz
    have hc := (pow_le_pow_left₀ hz.1 hz.2 2).trans hh
    have d := hasDerivAt_id' z
    have hd : HasDerivAt f (z^4*(1-z^2)/(2*(1+z^2))) z := by
      convert (hasDerivAt_arctan z).sub
        ((d.sub ((d.pow 3).div_const 3)).add ((d.pow 5).div_const 10)) using 1
      norm_num
      field_simp
      ring
    exact ⟨_,hd,div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hc)) (by positivity)⟩)
  have he : f 0 = 0 := by simp [f]
  rw [he] at h
  exact sub_nonneg.mp h

theorem gain (hv : 0 < v) (hu : v ≤ 1/2) :
    2-2*v/3+v^2/5 ≤ 2/√v*arctan (√v) := by
  have h := fifth (sqrt_nonneg v) (by rw [sq_sqrt hv.le]; linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/√v))
  apply le_of_eq
  rw [show (√v)^3 = (√v)^2*√v by ring,show (√v)^5 = ((√v)^2)^2*√v by ring,sq_sqrt hv.le]
  field_simp
  ring

theorem log_low (hv : 0 < v) (hu : v ≤ 1/2) : 4*v/5 ≤ log (1+v) := by
  have h : log (1+v) ≥ 2*v/(2+v) := by
    let f := fun t : ℝ => log (1+t) - 2*t/(2+t)
    have h := rising (f := f) hv.le (by
      intro z hz
      have hn := hz.1
      have d := hasDerivAt_id' z
      have hd : HasDerivAt f (z^2/((1+z)*(2+z)^2)) z := by
        convert ((d.const_add 1).log (by dsimp; positivity)).sub
          ((d.const_mul 2).div (d.const_add 2) (by dsimp; positivity)) using 1
        field_simp
        ring
      exact ⟨_,hd,by positivity⟩)
    rw [show f 0 = 0 by simp [f]] at h
    exact sub_nonneg.mp h
  apply le_trans _ h
  rw [le_div_iff₀ (by positivity : 0 < 2+v)]
  nlinarith

theorem first (hv : 0 < v) (hu : v ≤ 1/2) :
    21/100 ≤ E v (-1) ∧ E v (-1) ≤ 31/100+v/24 := by
  have hl : L v (-1) = log (1+v)-2*log 2 := by
    unfold L
    rw [show ((2+ -1:ℝ)^2+v)/4 = (1+v)/2^2 by ring,
      log_div (by positivity) (by positivity), log_pow]
    push_cast
    rfl
  have he : CriticalLog.E (-1) = 1-log 2 := by
    unfold CriticalLog.E
    rw [show (1:ℝ)+ -1/2 = 1/2 by norm_num, log_div (by norm_num) (by norm_num),log_one]
    ring
  constructor
  · rw [E,hl,show (2:ℝ)+ -1 = 1 by norm_num,div_one]
    nlinarith [gain hv hu,log_low hv hu,log_two_lt_d9,sq_nonneg (v-1/2)]
  · linarith [(MatchedEnergy.energy_error hv (le_refl (-1))).1,log_two_gt_d9]

theorem later (hv : 0 < v) (hx : -(1/2) ≤ x) :
    E v x ≤ v/24+2*x^2/9 := by
  have h := quadratic (c := 1/9) (f := fun z => CriticalLog.E (z/2))
    (by linarith : -1 ≤ 2*x) (by
    intro z hz
    have hp : 0 < 2+z/2 := by linarith
    refine ⟨1/(4*(2+z/2)^2),?_,by positivity,?_⟩
    · convert (critical_deriv (by linarith : -1 ≤ z/2)).comp z
        ((hasDerivAt_id' z).div_const 2) using 1
      field_simp
      ring
    · rw [div_le_iff₀ (by positivity : 0 < 4*(2+z/2)^2)]
      nlinarith [sq_nonneg (z+1)])
  simp only [show 2*x/2=x by ring,zero_div,show CriticalLog.E 0 = 0 by norm_num [CriticalLog.E]] at h
  linarith [h.2,(MatchedEnergy.energy_error hv (by linarith : -1 ≤ x)).1]

#print axioms fifth
#print axioms gain
#print axioms log_low
#print axioms first
#print axioms later
end
end Periodic.MatchedFirst
