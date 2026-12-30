import MatchedThirtyThree
import MatchedThirtyFour
namespace Periodic.MatchedJoined
open MatchedOrbit CriticalRoot EscapeLimit CriticalLog Real
noncomputable section
set_option maxHeartbeats 1200000

/-- The two sides do not pay the same price when replacing the
    physical correction by its asymptotic form. -/
theorem shift {u v J : ℝ} (hv : 0 < v) (hJ : 9 ≤ J)
    (hl : J < u) (hu : u < J+3) (he : u^2*v = 4*π^2) :
    v/6 ≤ π^2/(3*J) - (J-2)*v/12 ∧
    π^2/(3*J) - (J-2)*v/12 ≤ 3*v/4 := by
  have h0 : 0 < J := by linarith
  have hl' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h0.le hl.le 2) hv.le
  have hu' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (h0.trans hl).le hu.le 2) hv.le
  constructor
  · field_simp
    linarith only [he,hl']
  · field_simp
    linarith only [he,hu',mul_le_mul_of_nonneg_right hJ hv.le]

variable {v t : ℝ} {J : ℕ}

theorem signed (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hJ : 20 ≤ J)
    (he : G v = t/2^J) :
    -106*π^2/(3*(J:ℝ)^2) < 2*π/√v - J - phase (r t) + π^2/(3*J) ∧
    2*π/√v - J - phase (r t) + π^2/(3*J) < 31*π^2/(J:ℝ)^2 := by
  obtain ⟨hp,_,_,ha,hb⟩ := MatchedThirtyFour.bounds hv ht ht' hJ he
  obtain ⟨hl,hu⟩ := MatchedThirtyThree.equation_one hv ht ht' (by omega) he
  have h9 : (9:ℝ) ≤ J := by exact_mod_cast (show 9 ≤ J by omega)
  have h0 : (0:ℝ) < J := by linarith
  have hc := MatchedScale.circle hp
  obtain ⟨hs,hs'⟩ := shift hp h9 hl hu hc
  have hv' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le hl.le 2) hv
  have h1 : -106*π^2/(3*(J:ℝ)^2) ≤ -53*v/6 := by
    field_simp
    linarith only [hv',hc]
  have h2 : 31*v/4 ≤ 31*π^2/(J:ℝ)^2 := by
    field_simp
    linarith only [hv',hc]
  exact ⟨by linarith only [ha,hs,h1], by linarith only [hb,hs',h2]⟩

theorem joined (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hJ : 20 ≤ J)
    (he : G v = t/2^J) :
    |2*π/√v - J - phase (r t) + π^2/(3*J)| < 106*π^2/(3*(J:ℝ)^2) := by
  obtain ⟨a,b⟩ := signed hv ht ht' hJ he
  have h0 : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hc : 31*π^2/(J:ℝ)^2 ≤ 106*π^2/(3*(J:ℝ)^2) := by
    field_simp
    nlinarith [sq_nonneg π]
  rw [neg_mul, neg_div] at a
  exact abs_lt.mpr ⟨a,b.trans_le hc⟩

theorem uniform (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hJ : 20 ≤ J)
    (he : G v = t/2^J) :
    |2*π/√v - J - phase (r t) + π^2/(3*J)| < 349/(J:ℝ)^2 := by
  apply (joined hv ht ht' hJ he).trans
  have h0 : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  field_simp
  nlinarith [pi_lt_d4, pi_pos]

#print axioms shift
#print axioms signed
#print axioms joined
#print axioms uniform
end
end Periodic.MatchedJoined

