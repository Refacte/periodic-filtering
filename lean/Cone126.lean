import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Finset
namespace Filter126.Cone
variable {ι α : Type*} [MeasurableSpace α]

theorem budget (I : Finset ι) (a e : ι → ℝ)
    (ha : ∑ i ∈ I, a i ^ 2 ≤ 1) (he : ∑ i ∈ I, e i ^ 2 ≤ 1) :
    -1 ≤ ∑ i ∈ I, a i * e i := by
  have h : ∑ i ∈ I, -(a i ^ 2 + e i ^ 2) ≤ ∑ i ∈ I, 2 * (a i * e i) :=
    sum_le_sum (fun i _ => by nlinarith [sq_nonneg (a i + e i)])
  rw [sum_neg_distrib, sum_add_distrib, ← mul_sum] at h
  linarith

theorem integrate (I : Finset ι) (a : ι → ℝ) (μ : Measure α)
    (g : ι → α → ℝ) (hint : ∀ i ∈ I, Integrable (g i) μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ ∑ i ∈ I, a i * g i x) :
    0 ≤ ∑ i ∈ I, a i * ∫ x, g i x ∂μ := by
  have h := integral_nonneg_of_ae hp
  rw [integral_finset_sum I (f := fun i x => a i * g i x) (fun i hi => (hint i hi).const_mul (a i))] at h
  simp only [integral_const_mul] at h
  exact h

theorem separate (I : Finset ι) (a e t : ι → ℝ) (μ : Measure α)
    (g : ι → α → ℝ) (hint : ∀ i ∈ I, Integrable (g i) μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ ∑ i ∈ I, a i * g i x)
    (ha : ∑ i ∈ I, a i ^ 2 ≤ 1) (he : ∑ i ∈ I, e i ^ 2 ≤ 1)
    (gap : ∑ i ∈ I, a i * t i < -1) (h y : ℝ) (hh : 0 < h)
    (hobs : (∑ i ∈ I, a i * t i) + h * y =
      ∑ i ∈ I, a i * ((∫ x, g i x ∂μ) + e i)) : 0 < y := by
  simp only [mul_add, sum_add_distrib] at hobs
  by_contra! hn
  linarith [budget I a e ha he, integrate I a μ g hint hp, mul_nonpos_of_nonneg_of_nonpos hh.le hn]

#print axioms budget
#print axioms integrate
#print axioms separate
end Filter126.Cone
