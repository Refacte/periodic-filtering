import Hat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace Periodic.Growth
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {f : ℝ → ℝ}

/-- The Lipschitz radius alone controls the change in the derivative. -/
theorem derivative (hv : LipschitzWith 1 (deriv f)) {x : ℝ} (hx : 0 ≤ x) :
    |deriv f x| ≤ |deriv f 0| + x := by
  have h := lipschitzWith_iff_dist_le_mul.mp hv x 0
  rw [Real.dist_eq,Real.dist_eq,sub_zero,NNReal.coe_one,one_mul,abs_of_nonneg hx] at h
  linarith [abs_sub_abs_le_abs_sub (deriv f x) (deriv f 0)]

theorem quadratic (hf : Differentiable ℝ f) (hv : LipschitzWith 1 (deriv f))
    {x : ℝ} (hx : 0 ≤ x) :
    |f x| ≤ |f 0| + |deriv f 0| * x + x^2 := by
  have h : ∀ t ∈ Ico (0:ℝ) x, ‖deriv f t‖ ≤ |deriv f 0| + x := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact (derivative hv ht.1).trans (add_le_add le_rfl ht.2.le)
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hf t).hasDerivAt.hasDerivWithinAt) h x ⟨hx,le_rfl⟩
  rw [Real.norm_eq_abs,sub_zero] at he
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

theorem polynomial (hf : Differentiable ℝ f) (hv : LipschitzWith 1 (deriv f))
    {x : ℝ} (hx : 0 ≤ x) :
    |f x| ≤ (|f 0| + |deriv f 0| + 1)*(1+x^2) := by
  have h : x ≤ 1+x^2 := by nlinarith [sq_nonneg (x-1)]
  linarith [quadratic hf hv hx,mul_le_mul_of_nonneg_left h (abs_nonneg (deriv f 0)),
    mul_nonneg (abs_nonneg (f 0)) (sq_nonneg x)]

theorem weighted {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => (1+x^2)*Real.exp (-(b*x))) (Ioi 0) := by
  have h₀ := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=0) (p:=1) (by norm_num) le_rfl hb
  have h₂ := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=2) (p:=1) (by norm_num) le_rfl hb
  unfold IntegrableOn at *
  simpa only [Real.rpow_zero,Real.rpow_one,Real.rpow_two,neg_mul,add_mul] using h₀.add h₂

theorem pole {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b)
    (hf : Differentiable ℝ f) (hv : LipschitzWith 1 (deriv f)) :
    IntegrableOn (fun t => f t * (c * Real.exp (-(b*t)))) (Ioi 0) := by
  let C := |f 0| + |deriv f 0| + 1
  have hi := weighted hb
  unfold IntegrableOn at hi ⊢
  refine (hi.const_mul (C*c)).mono'
    ((hf.continuous.mul (continuous_const.mul (by fun_prop))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hc (Real.exp_pos _).le)]
  apply (mul_le_mul_of_nonneg_right (polynomial hf hv (mem_Ioi.mp ht).le)
    (mul_nonneg hc (Real.exp_pos _).le)).trans_eq
  unfold C
  ring

theorem finite (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hf : Differentiable ℝ f) (hv : LipschitzWith 1 (deriv f)) :
    IntegrableOn (fun t => f t * Hat.profile s a l t) (Set.Ioi 0) := by
  simp only [Hat.profile,Finset.mul_sum]
  exact integrable_finset_sum s (fun i hi => pole (ha i hi) (hl i hi) hf hv)

theorem samples {b : ℕ → ℝ}
    (hb : Summable (fun j : ℕ => (1+(j:ℝ)^2)*|b j|))
    (hf : Differentiable ℝ f) (hv : LipschitzWith 1 (deriv f)) :
    Summable (fun j : ℕ => b j * f j) := by
  refine Summable.of_norm_bounded (hb.mul_left (|f 0| + |deriv f 0| + 1)) ?_
  intro j
  rw [Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul_of_nonneg_left (polynomial hf hv (Nat.cast_nonneg j)) (abs_nonneg (b j))).trans_eq
  ring

#print axioms derivative
#print axioms quadratic
#print axioms polynomial
#print axioms weighted
#print axioms pole
#print axioms finite
#print axioms samples
end
end Periodic.Growth

