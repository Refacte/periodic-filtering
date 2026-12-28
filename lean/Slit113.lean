import Weighted112
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open MeasureTheory
noncomputable section
namespace Filter113.Slit
set_option maxHeartbeats 2400000

theorem logLower (u : ℝ) (hu : 0 ≤ u) (h1 : u ≤ 1) :
    u/2 ≤ Real.log (1+u) := by
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1+u))
  have hp : 0 < 1+u := by linarith
  field_simp
  nlinarith

theorem damp (u D : ℝ) (k : ℕ) (hu : 0 ≤ u) (h1 : u ≤ 1)
    (hk : 4*D ≤ (k:ℝ)) :
    Real.exp (D*u)/(1+u)^(k+1) ≤ Real.exp (-(k:ℝ)/4*u) := by
  have hp : 0 < 1+u := by linarith
  rw [← Real.exp_log hp, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (logLower u hu h1) (show 0 ≤ (k:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hk hu]

theorem moment (a d : ℝ) (ha : 0 < a) (hd : 0 ≤ d) :
    (∫ u in (0:ℝ)..d, u * Real.exp (-a*u)) ≤ 1/a^2 := by
  have deriv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => -(a*x+1)*Real.exp (-a*x)/a^2)
      (u*Real.exp (-a*u)) u := by
    intro u
    have h := ((((hasDerivAt_id' u).const_mul a).add_const 1).neg.mul
      ((hasDerivAt_id' u).const_mul (-a)).exp).div_const (a^2)
    convert h using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => deriv u)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [mul_zero, zero_add, Real.exp_zero, mul_one]
  have h : 0 ≤ (a*d+1)*Real.exp (-a*d)/a^2 := by positivity
  simp only [neg_mul, neg_div] at h ⊢
  linarith

theorem oneCut (f : ℝ → ℂ) (k : ℕ) (D d T : ℝ)
    (hk : 0 < k) (hD : 4*D ≤ (k:ℝ)) (hd : 0 ≤ d) (h1 : d ≤ 1) (ht : 0 ≤ T)
    (h : ∀ u ∈ Set.Ioc 0 d, ‖f u‖ ≤ T*u*Real.exp (D*u)/(1+u)^(k+1)) :
    ‖∫ u in (0:ℝ)..d, f u‖ ≤ 16*T/(k:ℝ)^2 := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hb : ∀ u ∈ Set.Ioc (0:ℝ) d, ‖f u‖ ≤ T*(u*Real.exp (-(k:ℝ)/4*u)) := by
    intro u hu
    apply (h u hu).trans
    rw [mul_div_assoc,mul_assoc T]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (damp u D k hu.1.le (hu.2.trans h1) hD) hu.1.le) ht
  apply (intervalIntegral.norm_integral_le_of_norm_le hd (Filter.Eventually.of_forall hb)
    (by apply Continuous.intervalIntegrable; fun_prop)).trans
  rw [intervalIntegral.integral_const_mul, neg_div]
  have hm := mul_le_mul_of_nonneg_left (moment ((k:ℝ)/4) d (by positivity) hd) ht
  convert hm using 1
  ring

#print axioms logLower
#print axioms damp
#print axioms moment
#print axioms oneCut
end Filter113.Slit
end
