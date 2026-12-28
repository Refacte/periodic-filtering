import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory
namespace Filter125.Cross
variable {α : Type*} [MeasurableSpace α]

theorem excess (p q : Measure α) [IsFiniteMeasure p] [IsFiniteMeasure q]
    (f : α → ℝ) (V D : ℝ) (hd : 0 < D)
    (hp : p.real Set.univ = D) (hq : q.real Set.univ = D)
    (hf : Integrable f p) (hg : Integrable f q)
    (h : ∀ᵐ x ∂p, ∀ᵐ y ∂q, f y - f x ≤ V) :
    (∫ y, f y ∂q) - (∫ x, f x ∂p) ≤ V * D := by
  have h1 : ∀ᵐ x ∂p, (∫ y, f y ∂q) / D ≤ f x + V := by
    filter_upwards [h] with x hx
    have h2 : (∫ y, f y ∂q) ≤ ∫ _y, f x + V ∂q :=
      integral_mono_ae hg (integrable_const _) (by
        filter_upwards [hx] with y hy
        linarith)
    rw [integral_const, hq, smul_eq_mul, mul_comm] at h2
    exact (div_le_iff₀ hd).mpr h2
  have h3 := integral_mono_ae (integrable_const _) (hf.add (integrable_const V)) h1
  simp only [Pi.add_apply, integral_const, hp, smul_eq_mul] at h3
  rw [integral_add hf (integrable_const V), integral_const, hp, smul_eq_mul,
    mul_div_cancel₀ _ hd.ne'] at h3
  linarith

theorem crossing (g p q : Measure α)
    [IsFiniteMeasure p] [IsFiniteMeasure q]
    (f : α → ℝ) (V D : ℝ) (hd : 0 < D)
    (hp : p.real Set.univ = D) (hq : q.real Set.univ = D)
    (hg : Integrable f g) (hf : Integrable f p) (hu : Integrable f q)
    (h : ∀ᵐ x ∂p, ∀ᵐ y ∂q, f y - f x ≤ V) :
    (∫ x, f x ∂(g+p)) - (∫ y, f y ∂(g+q)) ≥ -(V * D) := by
  rw [integral_add_measure hg hf,integral_add_measure hg hu]
  linarith [excess p q f V D hd hp hq hf hu h]

#print axioms excess
#print axioms crossing
end Filter125.Cross
