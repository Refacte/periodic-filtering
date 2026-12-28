import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Filter129.Margin

theorem simple {M x h : ℝ} (hm : 1 ≤ M) (_hx : 0 ≤ x) (hu : x ≤ M)
    (hh : 0 ≤ h) (hs : h*M^2 ≤ 1/4) :
    (x+h*M)^2 ≤ x^2+1 := by
  have h0 : 0 ≤ h*M := mul_nonneg hh (by linarith)
  have h1 : h*M ≤ 1/4 := by nlinarith [mul_le_mul_of_nonneg_left hm h0]
  have h2 : x*(h*M) ≤ 1/4 := by nlinarith [mul_le_mul_of_nonneg_right hu h0]
  nlinarith [mul_le_mul_of_nonneg_right h1 h0]

theorem repeated_min {M x h r : ℝ} (hm : 1 ≤ M) (hx : 0 ≤ x)
    (hh : 0 ≤ h) (hs : h*M ≤ 1/2) (hr : 2 ≤ r) :
    (x+h*M)^2 ≤ r*x^2+1 := by
  have h0 : 0 ≤ h*M := mul_nonneg hh (by linarith)
  have hh' := pow_le_pow_left₀ (add_nonneg hx h0) (add_le_add_right hs x) 2
  nlinarith [sq_nonneg (x-1/2), mul_le_mul_of_nonneg_right hr (sq_nonneg x)]

theorem feasible {M h r V s t : ℝ} (hm : 1 ≤ M) (hv : 0 ≤ V)
    (hh : 0 ≤ h) (hs : |s| ≤ M*V)
    (ht : |t| ≤ |s|+h*M*V)
    (hg : (r=1 ∧ h*M^2 ≤ 1/4) ∨ (2 ≤ r ∧ h*M ≤ 1/2)) :
    t^2 ≤ r*s^2+V^2 := by
  rcases hv.eq_or_lt with hv|hv
  · rw [← hv,mul_zero] at hs
    have hz : s = 0 := abs_nonpos_iff.mp hs
    rw [← hv,mul_zero,hz,abs_zero,add_zero] at ht
    simp [abs_nonpos_iff.mp ht,hz,← hv]
  let x := |s|/V
  have hx : 0 ≤ x := div_nonneg (abs_nonneg _) hv.le
  have hd : x*V = |s| := div_mul_cancel₀ _ hv.ne'
  have hu : x ≤ M := (div_le_iff₀ hv).mpr hs
  have hq : (x+h*M)^2 ≤ r*x^2+1 := by
    rcases hg with h1|h2
    · rw [h1.1,one_mul]
      exact simple hm hx hu hh h1.2
    exact repeated_min hm hx hh h2.2 h2.1
  have hp := mul_le_mul_of_nonneg_right hq (sq_nonneg V)
  rw [← mul_pow,add_mul,hd,add_mul,mul_assoc r,← mul_pow,hd,sq_abs] at hp
  rw [← sq_abs t]
  exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans (by linarith)

theorem quotient {V z M r γ S : ℝ} (hr : 0 ≤ r)
    (hg : 0 ≤ γ) (hz : z^2 ≤ M^2*V) (hs : γ*V ≤ S) :
    (γ/(1+r*M^2))*(V+r*z^2) ≤ S := by
  have hw : 0 < 1+r*M^2 := by nlinarith [mul_nonneg hr (sq_nonneg M)]
  have hu := mul_le_mul_of_nonneg_left hz hr
  rw [div_mul_eq_mul_div,div_le_iff₀ hw]
  nlinarith [mul_le_mul_of_nonneg_left hu hg, mul_le_mul_of_nonneg_right hs hw.le]

#print axioms simple
#print axioms repeated_min
#print axioms feasible
#print axioms quotient
end Filter129.Margin
