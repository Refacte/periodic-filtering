import EvenScalar
import EvenShape
namespace Periodic.EvenCross
noncomputable section
open Real EvenScalar
set_option maxHeartbeats 2400000

theorem moment {u s L P : ℝ} (hs : 0 < s) (hs' : s ≤ 0.082) (hl : L*s ≤ 0.636)
    (hu : s^2=16*u) (hp : 0 ≤ P) (h : (1-(1+L)*u)*P ≤ L^2) :
    P ≤ 1.01 * L^2 := by
  have a : (1+L)*u ≤ 0.004 := by
    have b := mul_le_mul_of_nonneg_right (show s+L*s ≤ 0.718 by linarith) hs.le
    linarith only [b,hs',hu,congrArg (L * ·) hu]
  linarith only [mul_le_mul_of_nonneg_right a hp,h,hp]

theorem upper {s a b L P x : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (g : a^2 ≤ b^2+s^2) (h : b < 0.51*s) (hp : 0 ≤ P)
    (hm : P ≤ 1.01*L^2) (hl : L^2*s ≤ 5)
    (hL : 0 ≤ L) (hsL : L*s ≤ 0.636)
    (hx : x ≤ exp (L*a)*P*a*b/2) : x < 3*s := by
  have h₁ := mul_self_lt_mul_self hb h
  have h₂ : a ≤ 1.123*s := by
    by_contra! c
    nlinarith only [g,h₁,sq_nonneg s,mul_self_lt_mul_self (by positivity : 0 ≤ 1.123*s) c]
  have h₃ : L*a ≤ 0.715 := by linarith only [mul_le_mul_of_nonneg_left h₂ hL,hsL]
  have h₄ := (exp_le_exp.mpr h₃).trans near.1.le
  apply EvenShape.small hs hb g h hp hm hl
  exact hx.trans (by gcongr)

theorem lower {t M x y z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 0.082)
    (hm : 7.78 ≤ M) (hy : y ≤ 2/2400)
    (h : (1-t)*(1-x)=t*y+z) (hj : z ≤ exp (-(M*t))) : 5*t ≤ x := by
  have h₁ : z ≤ exp (-(7.78*t)) :=
    hj.trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hm ht)))
  apply (mul_le_mul_iff_right₀ (show 0 < 1-t by linarith)).mp
  linarith only [h,mul_le_mul_of_nonneg_left hy ht,h₁,chord ht ht']

theorem lift {t L s x y z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 0.625*s)
    (hs : s ≤ 0.082) (hl : 0 ≤ L) (hL : L*s ≤ 0.636)
    (hy : 0 ≤ y) (h : (1-t)*(1-x)=t*y+z) (hj : (1-t)^2*exp (-(L*t)) ≤ z) :
    x ≤ 0.37 := by
  have h₁ : L*t ≤ 0.398 := by linarith only [mul_le_mul_of_nonneg_left ht' hl,hL]
  have h₂ := (exp_le_exp.mpr h₁).trans near.2.le
  have h₃ : 0.67 ≤ exp (-(L*t)) := by
    rw [exp_neg,←one_div,le_div_iff₀ (exp_pos _)]
    linarith
  have h₄ : 0 < 1-t := by linarith
  have h₅ : (1-t)*0.67 ≤ 1-x := by
    apply (mul_le_mul_iff_right₀ h₄).mp
    linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (1-t)),hj,h,mul_nonneg ht hy]
  linarith

theorem terminal {e x y q : ℝ} (he : 0 ≤ e) (hq : 0 < q) (hy : y ≤ 2*q)
    (hp : 0 < e → 0 < y ∧ e*((1-e)^2-x) ≤ (1-e)*y)
    (h : 0 < y → 0 < x → x ≤ 0.37) :
    e*((1-e)^2-0.37) ≤ 2*q := by
  rcases he.eq_or_lt with v|v
  · rw [←v]
    linarith
  obtain ⟨u,w⟩ := hp v
  have hx : x ≤ 0.37 := by
    by_cases a : 0 < x
    · exact h u a
    linarith
  linarith only [mul_le_mul_of_nonneg_left hx he,mul_nonneg he u.le,hy,w]

#print axioms moment
#print axioms upper
#print axioms lower
#print axioms lift
#print axioms terminal
end
end Periodic.EvenCross
