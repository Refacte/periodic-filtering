import PhaseTail
namespace Periodic.PhaseDefect
open Finset Real PhaseAngle PhaseGame PhaseCount PhaseTail
noncomputable section
set_option maxHeartbeats 2000000
variable {p q s r w d z x y : ℝ} {n k i m : ℕ} {u : ℕ → ℝ}

theorem atan_low (hd : 0 < d) (hw : 0 < w) :
    (3-(d^2+w^2))/2 ≤ arctan (w/d)/w := by
  let v := d*√(1+(w/d)^2)
  have hv : 0 < v := by unfold v; positivity
  have e : v^2 = d^2+w^2 := by
    unfold v
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have h := Real.sin_le (arctan_pos.mpr (div_pos hw hd)).le
  rw [Real.sin_arctan, div_div] at h
  have h' : w/v ≤ arctan (w/d) := h
  apply le_trans _ (div_le_div_of_nonneg_right h' hw.le)
  rw [← e, div_div]
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (v-1)) (show 0 ≤ v+2 by linarith)]

theorem atan_high (hd : 1/4 ≤ d) (hw : 0 < w) :
    arctan (w/d)/w ≤ 1-(d-1)+4*(d-1)^2 := by
  have hd' : 0 < d := by linarith
  apply le_trans (div_le_div_of_nonneg_right
    (PhaseFair.atan_strict (div_pos hw hd')).le hw.le)
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (d-1)) (show 0 ≤ 4*d-1 by linarith)]

theorem relative (hd : 1/4 ≤ d) (hw : 0 < w) (hr : 0 < r)
    (hz : (d-1)^2+w^2 ≤ z) :
    |arctan (w/d)/w-1| ≤ 1/r+(r+4)*z := by
  have hu : (d-1)^2 ≤ z := by nlinarith
  have h0 : 0 ≤ z := le_trans (sq_nonneg _) hu
  have e : |d-1| ≤ 1/r+r*z := by
    have l := mul_le_mul_of_nonneg_left hu hr.le
    have t := mul_le_mul_of_nonneg_left l hr.le
    rw [abs_le]
    constructor
    · field_simp
      nlinarith only [t,sq_nonneg (r*(d-1)+1/2)]
    · field_simp
      nlinarith only [t,sq_nonneg (r*(d-1)-1/2)]
  rw [abs_le] at e ⊢
  constructor
  · nlinarith only [atan_low (by linarith : 0 < d) hw,e.2,hz,h0]
  · nlinarith only [atan_high hd hw,e.1,hu]

theorem variance (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (e : 2*p*q*(y-x) = s^2+q*x^2+p*y^2) :
    (den p q x y/(2*p*q)-1)^2 + (s/(2*p*q))^2 ≤ (y-x)/(2*p*q) := by
  have v : den p q x y = 2*p*q+q*x-p*y := by
    unfold den
    linear_combination (y-x)/2*hpq
  have w : (q*x-p*y)^2+s^2+p*q*(x+y)^2 = 2*p*q*(y-x) := by
    linear_combination -e+(q*x^2+p*y^2)*hpq
  rw [v]
  field_simp
  nlinarith only [w,mul_nonneg (mul_pos hp hq).le (sq_nonneg (x+y))]

theorem cell (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hr : 0 < r) (hi : i < n+1) :
    |angle p q s (u i) (u (i+1))/(s/(2*p*q))-1| ≤
    1/r + (r+4)*((u (i+1)-u i)/(2*p*q)) := by
  have h : 1/4 ≤ den p q (u i) (u (i+1))/(2*p*q) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*p*q)]
    linarith only [(hc.2.2.2 i hi).1]
  have g := relative h (by positivity : 0 < s/(2*p*q)) hr (variance hp hq hpq (hc.2.2.1 i hi))
  rw [div_div_div_cancel_right₀ (by positivity : 2*p*q ≠ 0)] at g
  exact g

#print axioms atan_low
#print axioms atan_high
#print axioms relative
#print axioms variance
#print axioms cell
end
end Periodic.PhaseDefect
