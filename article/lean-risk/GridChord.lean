import GridBudget
namespace Periodic.GridChord
noncomputable section
set_option maxHeartbeats 1200000
variable {u δ w d a c A C y : ℝ}

theorem slope (hu : 0 < u) (hw : 2*u < w)
    (h : 7*w/8 ≤ A-C) (ha : |a-A| ≤ u/512) (hc : |c-C| ≤ u/512) :
    3*w ≤ 4*(a-c) := by
  linarith only [hu,hw,h,(abs_le.mp ha).1,(abs_le.mp hc).2]

theorem perturb (hd : 0 ≤ d) (hd' : d ≤ w)
    (ha : |a-A| ≤ u/512) (hc : |c-C| ≤ u/512)
    (h : |w*A-d*(A-C)| ≤ w*(w^2/256+u/128)) :
    |w*a-d*(a-c)| ≤ w*(w^2/256+u/128+u/512) := by
  have p := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hd')
  have q := mul_le_mul_of_nonneg_left hc hd
  have r : w*a-d*(a-c) = (w*A-d*(A-C))+((w-d)*(a-A)+d*(c-C)) := by ring
  rw [r]
  refine (abs_add_le _ _).trans ?_
  apply (add_le_add h (abs_add_le _ _)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hd,abs_of_nonneg (sub_nonneg.mpr hd')]
  linarith only [p,q]

theorem location (hu : 0 < u) (hw : 2*u < w) (hg : δ ≤ u/512)
    (hs : 3*w ≤ 4*(a-c)) (hf : |y-w*a/(a-c)| ≤ δ)
    (hh : |w*a-d*(a-c)| ≤ w*(w^2/256+u/128+u/512)) :
    |y-d| ≤ u/16+w^2/128 := by
  have hp : 0 < a-c := by linarith
  have h : |w*a/(a-c)-d| ≤ u/32+w^2/128 := by
    rw [div_sub' hp.ne',mul_comm (a-c) d,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    have g := mul_le_mul_of_nonneg_left hs (show 0 ≤ u/32+w^2/128 by positivity)
    apply hh.trans
    have hw0 := (show 0 < w by linarith)
    linarith only [g,mul_pos hw0 hu,pow_pos hw0 3]
  linarith only [abs_sub_le y (w*a/(a-c)) d, hf,h,hg,hu]

theorem finite (hu : 0 < u) (hw : 2*u < w) (hg : δ ≤ u/512)
    (hd : 0 ≤ d) (hd' : d ≤ w)
    (h : 7*w/8 ≤ A-C) (ha : |a-A| ≤ u/512) (hc : |c-C| ≤ u/512)
    (hr : |w*A-d*(A-C)| ≤ w*(w^2/256+u/128))
    (hf : |y-w*a/(a-c)| ≤ δ) :
    3*w ≤ 4*(a-c) ∧ |y-d| ≤ u/16+w^2/128 := by
  have hs := slope hu hw h ha hc
  exact ⟨hs,location hu hw hg hs hf (perturb hd hd' ha hc hr)⟩

#print axioms slope
#print axioms perturb
#print axioms location
#print axioms finite
end
end Periodic.GridChord
