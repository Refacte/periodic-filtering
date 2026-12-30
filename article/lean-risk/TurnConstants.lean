import LogBound
namespace Periodic.TurnConstants
noncomputable section
set_option maxHeartbeats 2700000

theorem linearize {t e L D : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 0.015)
    (e0 : 0 ≤ e) (l0 : 0 ≤ L)
    (d : D ≤ t/(1-t) + L*e/(1-t)^2) :
    D ≤ 1.016*t + 1.031*L*e := by
  have h : 0 < 1-t := by linarith
  apply d.trans
  apply add_le_add
  · apply (div_le_iff₀ h).mpr
    nlinarith
  · apply (div_le_iff₀ (pow_pos h 2)).mpr
    have r : 1 ≤ 1.031*(1-t)^2 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.985)
        (show 0.985 ≤ 1-t by linarith) 2]
    linarith only [mul_le_mul_of_nonneg_left r (mul_nonneg l0 e0)]

theorem absorb {t e L D A B : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 0.015)
    (e0 : 0 ≤ e) (e1 : e ≤ 0.001) (l0 : 0 ≤ L)
    (a0 : 0 ≤ A) (a : A ≤ 2*t+e^2)
    (d : D ≤ t/(1-t) + L*e/(1-t)^2)
    (cap : A*L ≤ B) :
    A*D ≤ 2.04*t^2 + (0.00002 + 1.031*B)*e := by
  have m := mul_le_mul_of_nonneg_left (linearize t0 t1 e0 l0 d) a0
  have k := mul_le_mul_of_nonneg_left a t0
  have j := mul_le_mul_of_nonneg_right cap e0
  have u := mul_le_mul_of_nonneg_right (mul_le_mul t1 e1 e0 (by norm_num)) e0
  linarith only [m,k,j,u,sq_nonneg t,e0]

theorem small {t e L D A G S : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 0.015)
    (e0 : 0 ≤ e) (e1 : e ≤ 0.001) (l0 : 0 ≤ L)
    (ts : t ≤ 0.72*S) (ls : L*S ≤ 0.159) (cut : e^2 ≤ 0.1*S)
    (a0 : 0 ≤ A) (a : A ≤ 2*t+e^2) (g : t^2 + 1.99*e ≤ G)
    (d : D ≤ t/(1-t) + L*e/(1-t)^2) :
    (0.84*S^2 ≤ e → A*D ≤ 3/5*G) ∧ (0.44*S^2 ≤ e → A*D ≤ 0.85*G) := by
  have cap : A*L ≤ 1.54*0.159 := by
    have h : A ≤ 1.54*S := by linarith
    linarith [mul_le_mul_of_nonneg_right h l0]
  have r := absorb t0 t1 e0 e1 l0 a0 a d cap
  have b : A*D ≤ 2.04*t^2 + 0.26*e := by linarith
  have j : t^2 ≤ 0.72^2*S^2 := by linarith [pow_le_pow_left₀ t0 ts 2]
  exact ⟨fun x => LogBound.fast j x b g, fun x => by linarith [sq_nonneg S]⟩

theorem large {t e L D A G S : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 0.015)
    (e0 : 0 ≤ e) (e1 : e ≤ 0.001) (l0 : 0 ≤ L)
    (ts : t ≤ 0.72*S) (ls : L*S ≤ 0.159) (cut : 0.1*S ≤ e^2)
    (a0 : 0 ≤ A) (a : A ≤ 2*t+e^2) (g : t^2 + 1.99*e ≤ G)
    (d : D ≤ t/(1-t) + L*e/(1-t)^2) (bound : A ≤ 4*S) :
    A*D ≤ 0.34*G := by
  have cap : A*L ≤ 4*0.159 := by linarith [mul_le_mul_of_nonneg_right bound l0]
  have r := absorb t0 t1 e0 e1 l0 a0 a d cap
  have k : t ≤ 7.2*e^2 := by linarith
  have j : t^2 ≤ 0.001*e := by
    linarith [pow_le_pow_left₀ t0 k 2,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ e0 e1 3) e0]
  linarith

#print axioms linearize
#print axioms absorb
#print axioms small
#print axioms large
end
end Periodic.TurnConstants
