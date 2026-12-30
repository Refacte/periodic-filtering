import MatchedHalf
namespace Periodic.MatchedHit
open MatchedOrbit EscapeOrbit EscapeLimit Real
noncomputable section
set_option maxHeartbeats 1400000
variable {v t : ℝ} {J j : ℕ}

theorem upper (hv : 0 ≤ v) (hu : v ≤ 1/2)
    (h1 : 5/2 ≤ yval v (j+1)) (h2 : yval v (j+1) ≤ 145/32) :
    2^(j+1)*G v < 1 := by
  have hh := (bounds hv (by omega : 0 < j+1)).2
  have hy : 0 < yval v (j+1) := by linarith
  have hc : yval v (j+1)/2*(1+(1+v)/(yval v (j+1))^2) =
      yval v (j+1)/2+(1+v)/(2*yval v (j+1)) := by field_simp
  have hd : (1+v)/(2*yval v (j+1)) ≤ 3/10 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hl : log (yval v (j+1)/2*(1+(1+v)/(yval v (j+1))^2)) < 1 :=
    (log_lt_iff_lt_exp (by positivity)).mpr (by linarith only [hc,h2,hd,exp_one_gt_d9])
  rw [log_mul (by positivity) (by positivity)] at hl
  linarith only [hh,hl]

theorem lower (hv : 0 ≤ v) (h1 : 5/2 ≤ yval v (j+1)) : 1/2 < 2^(j+2)*G v := by
  have ha : 29/8 ≤ yval v (j+2) := by rw [yval, f]; nlinarith
  have hb : 0 < yval v (j+2) := by linarith
  have hh := (bounds hv (by omega : 0 < j+2)).1
  have hx : exp (1/2) * exp (1/2) = exp 1 := by rw [← exp_add]; norm_num
  have h : 1/2 < log (yval v (j+2)/2) :=
    (lt_log_iff_exp_lt (by positivity)).mpr (by nlinarith [exp_one_lt_d9])
  linarith only [hh,h]

theorem refine_upper (hv : 0 ≤ v) (hle : 2^(j+2)*G v ≤ 1) : x v j ≤ 13/10 := by
  by_contra! h
  unfold x at h
  have h1 : 629/200 ≤ yval v (j+1) := by rw [yval, f]; nlinarith
  have h2 : 5445/1000 ≤ yval v (j+2) := by rw [yval, f]; nlinarith
  have hy : 0 < yval v (j+2) := by linarith
  have hh := (bounds hv (by omega : 0 < j+2)).1
  have hl : yval v (j+2)/2 ≤ exp 1 :=
    (log_le_iff_le_exp (by positivity)).mp (by linarith only [hh,hle])
  linarith only [hl,h2,exp_one_lt_d9]

theorem hit (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hJ : 9 ≤ J)
    (he : G v = t/2^J) : 0 < v ∧ v ≤ 1/2 ∧ ∃ j : ℕ, 1 ≤ j ∧
    (∀ i < j, x v i < 1) ∧ 1 ≤ x v j ∧ x v j ≤ 7/4 ∧ j+2 ≤ J ∧
    J ≤ j+3 ∧ (J=j+3 → x v j ≤ 13/10) := by
  obtain ⟨hv0,hu⟩ := MatchedHalf.parameter hv ht ht' hJ he
  obtain ⟨j,hj,hall,hz,hz'⟩ := MatchedHalf.first hv0 hu
  obtain ⟨h1,h2⟩ := MatchedHalf.next_range hv hu hz hz'
  have heq : 2^J * G v = t := by rw [he, mul_div_cancel₀ _ (by positivity)]
  refine ⟨hv0,hu,j,hj,hall,hz,hz',?_,?_,?_⟩
  · by_contra! h
    have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (show J ≤ j+1 by omega)) (EscapeContinuity.nonneg hv)
    linarith only [ht,hpow,heq,upper hv hu h1 h2]
  · by_contra! h
    have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (show (j+2)+2 ≤ J by omega)) (EscapeContinuity.nonneg hv)
    rw [pow_add _ (j+2)] at hpow
    linarith only [ht',hpow,heq,lower hv h1]
  · intro hh
    apply refine_upper hv
    rw [hh,pow_succ _ (j+2)] at heq
    linarith only [ht',heq]

#print axioms upper
#print axioms lower
#print axioms refine_upper
#print axioms hit
end
end Periodic.MatchedHit

