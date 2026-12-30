import MatchedBalance
import MatchedPlace
import MatchedScale
namespace Periodic.MatchedThirtyFour
open MatchedOrbit CriticalRoot EscapeLimit CriticalLog Real
noncomputable section
set_option maxHeartbeats 1300000
variable {v t : ℝ} {J : ℕ}

theorem bounds (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hJ : 20 ≤ J)
    (he : G v = t/2^J) :
    0 < v ∧ (J:ℝ)-1 ≤ 2*π/√v ∧ 2*π/√v ≤ (J:ℝ)+8 ∧
    -9*v < 2*π/√v - J - phase (r t) + (J-2:ℝ)*v/12 ∧
    2*π/√v - J - phase (r t) + (J-2:ℝ)*v/12 < 7*v := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 2 ≤ J by omega)
  rw [Nat.add_comm] at hs
  subst J
  obtain ⟨hp,hu,hz,hzr,hr,hd⟩ := MatchedPlace.place hv ht ht' hJ he
  obtain ⟨a,b⟩ := MatchedBalance.elementary hp hu hz (hzr.trans hr)
  obtain ⟨c,d⟩ := MatchedBalance.signed hp hz hzr hr hd
  push_cast
  rw [add_sub_cancel_right]
  exact ⟨hp,a,b,c,d⟩

theorem equation_two (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hJ : 20 ≤ J)
    (he : G v = t/2^J) :
    |2*π/√v - J - phase (r t) + (J-2:ℝ)*v/12| ≤ 24*v := by
  obtain ⟨_,_,_,a,b⟩ := bounds hv ht ht' hJ he
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem equation_three (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hJ : 20 ≤ J)
    (he : G v = t/2^J) :
    |2*π/√v - J - phase (r t) + π^2/(3*J)| ≤ 1000/(J:ℝ)^2 := by
  obtain ⟨hp,hl,hu,a,b⟩ := bounds hv ht ht' hJ he
  apply MatchedScale.close (by exact_mod_cast hJ) hp hl hu (MatchedScale.circle hp)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem four_hundred (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hJ : 20 ≤ J)
    (he : G v = t/2^J) :
    |2*π/√v - J - phase (r t) + π^2/(3*J)| ≤ 400/(J:ℝ)^2 := by
  obtain ⟨hp,hl,hu,a,b⟩ := bounds hv ht ht' hJ he
  have hj : (20:ℝ) ≤ J := by exact_mod_cast hJ
  have h0 : (0:ℝ) < J := by linarith
  have h := MatchedScale.circle hp
  have h1 : 19/20*J ≤ 2*π/√v := by linarith
  have h2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h1 2) hv
  have h3 : π^2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have h4 : 9*v ≤ 400/(J:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h,h2,h3,sq_nonneg π]
  have h5 : (J-2:ℝ)*v/12 ≤ π^2/(3*J) := by
    have h6 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ J-1) hl 2) hv
    field_simp
    linarith only [h6,h,hv]
  have h7 := (abs_le.mp (MatchedScale.correction hj hp hl hu h)).2
  have h8 := MatchedScale.size hj hp hl h
  have h9 : 7*v ≤ 315/(J:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h8]
  have h10 : 315/(J:ℝ)^2 + 83/(J:ℝ)^2 ≤ 400/(J:ℝ)^2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact abs_le.mpr ⟨by linarith only [a,h4,h5], by linarith only [b,h7,h9,h10]⟩

#print axioms bounds
#print axioms equation_two
#print axioms equation_three
#print axioms four_hundred
end
end Periodic.MatchedThirtyFour

