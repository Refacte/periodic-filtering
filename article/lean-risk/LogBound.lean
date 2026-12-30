import LogStrip
namespace Periodic.LogBound
noncomputable section
open LogStrip
set_option maxHeartbeats 2000000

theorem fast {t e S D G : ℝ}
    (a : t^2 ≤ 0.72^2*S^2) (b : 0.84*S^2 ≤ e)
    (d : D ≤ 2.04*t^2 + 0.26*e) (g : t^2 + 1.99*e ≤ G) :
    D ≤ 3/5*G := by
  linarith [sq_nonneg S]

theorem slow {t e D G : ℝ} (a : t^2 ≤ 0.001*e)
    (d : D ≤ 2.04*t^2 + 0.66*e) (g : t^2 + 1.99*e ≤ G) :
    D ≤ 3/5*G := by
  linarith [sq_nonneg t]

theorem change {a b e f p q : ℝ} (order : a ≤ b) (hb : b ≤ 1)
    (step : p < q) (p0 : 0 < p) (ha : 0 ≤ a)
    (ea : 2*p=2*a+a^2-e^2) (eb : 2*q=2*b+b^2-f^2)
    (h : f ≤ e) (hf : 0 < f) (hsm : f ≤ 0.001)
    (theta : q ≤ b^2) :
    let u := 2*e-e^2+a^2-p
    let v := 2*f-f^2+b^2-q
    (u-v)*f ≤ 3*(q-p) ∧ q ≤ f^4 ∧ f ≤ v := by
  dsimp
  have d : e^2-f^2 ≤ 2*(q-p) := by nlinarith
  have k : (e-f)*f ≤ q-p := by nlinarith [sq_nonneg (e-f)]
  have l : (2*e-e^2+a^2-p-(2*f-f^2+b^2-q)) ≤ 2*(e-f)+(q-p) := by nlinarith
  have r : b ≤ f^2 := by nlinarith
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right l hf.le,mul_le_mul_of_nonneg_left (show f ≤ 1 by linarith) (sub_nonneg.mpr step.le)]
  · nlinarith [pow_le_pow_left₀ (ha.trans order) r 2, show (f^2)^2=f^4 by ring]
  · nlinarith

theorem active {u v f p q : ℝ} (p0 : 0 < p) (step : p < q) (h : v ≤ u)
    (hf : 0 < f) (hsm : f ≤ 0.001)
    (a : (u-v)*f ≤ 3*(q-p)) (b : q ≤ f^4) (c : f ≤ v) :
    gap u v ≤ 0.000003 ∧ gap u v ≤ 0.000003 * gap p q := by
  have q0 := p0.trans step
  have v0 := hf.trans_le c
  have u0 := v0.trans_le h
  have a1 := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h)
  have a2 := mul_le_mul_of_nonneg_right a (show 0 ≤ f^3 by positivity)
  have m : 3*f^3 ≤ 0.000003*v := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.le hsm 2) hf.le]
  have key : (u-v)*q ≤ 0.000003*v*(q-p) := by
    linarith [show (u-v)*f^4=(u-v)*f*f^3 by ring,show 3*(q-p)*f^3=3*f^3*(q-p) by ring,
      mul_le_mul_of_nonneg_right m (sub_nonneg.mpr step.le)]
  have z := Real.log_le_sub_one_of_pos (div_pos u0 v0)
  rw [Real.log_div u0.ne' v0.ne'] at z
  have b1 : gap u v * v ≤ u-v := by
    unfold gap
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log v0 h))]
    nlinarith only [(le_div_iff₀ v0).mp (show Real.log u-Real.log v+1 ≤ u/v by linarith)]
  have b2 := absolute p0 q0 step.le le_rfl
  rw [abs_of_nonpos (sub_nonpos.mpr step.le)] at b2
  have b3 := mul_le_mul_of_nonneg_right b1 q0.le
  constructor
  · apply le_of_mul_le_mul_right _ (mul_pos v0 q0)
    nlinarith only [key,b3,mul_pos v0 p0]
  · apply le_of_mul_le_mul_right _ (mul_pos v0 q0)
    nlinarith only [key,b3,mul_le_mul_of_nonneg_left b2 v0.le]

#print axioms fast
#print axioms slow
#print axioms change
#print axioms active
end
end Periodic.LogBound
