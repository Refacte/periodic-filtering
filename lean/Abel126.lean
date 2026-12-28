import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory
namespace Filter126.Abel
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem two_levels (μ : Measure α) [IsFiniteMeasure μ] (F P : α → ℝ)
    (a b t : ℝ) (hm : μ.real Set.univ = 1)
    (hf : Integrable F μ) (hp : Integrable P μ)
    (h : ∀ᵐ x ∂μ, -a - (b-a)*P x ≤ F x) (ht : (∫ x, P x ∂μ) = t) :
    -a - (b-a)*t ≤ ∫ x, F x ∂μ := by
  have h₁ := integral_mono_ae ((integrable_const (-a)).sub (hp.const_mul (b-a))) hf h
  simp only [Pi.sub_apply] at h₁
  rw [integral_sub (integrable_const _) (hp.const_mul _),
    integral_const_mul, integral_const, hm, smul_eq_mul, one_mul, ht] at h₁
  exact h₁

theorem signed_prefix (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : α → β → ℝ) (P : α → ℝ)
    (a b t : ℝ) (hm : μ.real Set.univ = 1)
    (hi : Integrable (Function.uncurry f) (μ.prod ν))
    (hp : Integrable P μ)
    (h : ∀ᵐ x ∂μ, -a - (b-a)*P x ≤ ∫ y, f x y ∂ν)
    (ht : (∫ x, P x ∂μ) = t) :
    -a - (b-a)*t ≤ ∫ y, ∫ x, f x y ∂μ ∂ν := by
  rw [← integral_integral_swap hi]
  exact two_levels μ (fun x => ∫ y, f x y ∂ν) P a b t hm hi.integral_prod_left hp h ht

theorem level_indicator (a b t z : ℝ) (s : Prop) [Decidable s]
    (hs : s → -b ≤ z) (hn : ¬s → -a ≤ z) (ht : t = if s then 1 else 0) :
    -a - (b-a)*t ≤ z := by
  rw [ht]
  split
  · rename_i h
    linarith [hs h]
  · rename_i h
    linarith [hn h]

#print axioms two_levels
#print axioms signed_prefix
#print axioms level_indicator
end Filter126.Abel
