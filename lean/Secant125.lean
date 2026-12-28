import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory
namespace Filter125.Secant

theorem secant (a b x f : ℝ) (hx : 0 < x)
    (h : f*(x-a)*(x-b) ≤ 0) :
    (a*b)*(f/x) ≤ (a+b)*f - f*x := by
  rw [← mul_div_assoc,div_le_iff₀ hx]
  linarith

theorem propagate {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f x : α → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hf : Integrable f μ) (hg : Integrable (fun t => f t / x t) μ)
    (hh : Integrable (fun t => f t * x t) μ)
    (hx : ∀ᵐ t ∂μ, 0 < x t) (h : ∀ᵐ t ∂μ, f t*(x t-a)*(x t-b) ≤ 0)
    (hz : (∫ t, f t ∂μ) = 0) (hp : 0 < ∫ t, f t/x t ∂μ) :
    (∫ t, f t*x t ∂μ) < 0 := by
  have hu : (∫ t, a*b*(f t/x t) ∂μ) ≤ ∫ t, ((a+b)*f t-f t*x t) ∂μ := by
    apply integral_mono_ae (hg.const_mul _) ((hf.const_mul _).sub hh)
    filter_upwards [hx,h] with t ht hs
    exact secant a b _ _ ht hs
  rw [integral_sub (hf.const_mul _) hh,integral_const_mul,integral_const_mul,hz] at hu
  linarith [mul_pos (mul_pos ha hb) hp]

theorem weighted {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (v d : α → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hd : Integrable d μ) (hv : Integrable (fun t => v t * d t) μ)
    (h : ∀ᵐ t ∂μ, 0 ≤ (v t-c)*d t) (hm : 0 ≤ ∫ t, d t ∂μ) :
    0 ≤ ∫ t, v t * d t ∂μ := by
  have hh : (∫ t, c*d t ∂μ) ≤ ∫ t, v t*d t ∂μ := by
    apply integral_mono_ae (hd.const_mul _) hv
    filter_upwards [h] with t ht
    change c * d t ≤ v t * d t
    linarith
  rw [integral_const_mul] at hh
  exact (mul_nonneg hc hm).trans hh

#print axioms secant
#print axioms propagate
#print axioms weighted
end Filter125.Secant
