import Hat
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Exact areas and sample totals for a finite bank on any shifted half-line. -/
namespace Periodic.Area
noncomputable section
open MeasureTheory Taper
variable {ι : Type*}
set_option maxHeartbeats 700000

theorem pole_integrable (a : ℝ) {l : ℝ} (hl : 0 < l) (c : ℝ) :
    IntegrableOn (fun x : ℝ => a * Real.exp (-(l*x))) (Set.Ioi c) := by
  have h := integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) c
  unfold IntegrableOn at h ⊢
  simpa only [neg_mul] using h.const_mul a

theorem pole_area (a : ℝ) {l : ℝ} (hl : 0 < l) (c : ℝ) :
    (∫ x : ℝ in Set.Ioi c, a * Real.exp (-(l*x))) =
      Real.exp (-(l*(c-1))) * (a * Real.exp (-l) / l) := by
  simp_rw [← neg_mul]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hl)]
  rw [show -l*c = -l*(c-1) + -l by ring, Real.exp_add]
  ring

theorem one_bound {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) :
    a * Real.exp (-l) / l ≤ scale a l := by
  have hp : 0 < Real.exp l - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hl)
  have h : Real.exp (-l) * (Real.exp l - 1) ≤ l := by
    rw [mul_sub,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    linarith [Real.add_one_le_exp (-l)]
  rw [scale,div_le_div_iff₀ hl hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left h ha

theorem samples_pole (a : ℝ) {l : ℝ} (hl : 0 < l) (c : ℝ) :
    HasSum (fun n : ℕ => a * Real.exp (-(l*((n:ℝ)+c))))
      (Real.exp (-(l*(c-1))) * scale a l) := by
  apply ((gram_sum a hl).mul_left (Real.exp (-(l*(c-1))))).congr_fun
  intro n
  rw [gram,show -(l*((n:ℝ)+c)) = -(l*(c-1)) + -(l*((n:ℝ)+1)) by ring,Real.exp_add]
  ring

/-- Both the tail area and sampled total are explicit, including noninteger shifts. -/
theorem exact_bank (s : Finset ι) (a l : ι → ℝ) (hl : ∀ i ∈ s, 0 < l i) (c : ℝ) :
    IntegrableOn (Hat.profile s a l) (Set.Ioi c) ∧
    (∫ x in Set.Ioi c, Hat.profile s a l x) =
      (∑ i ∈ s, Real.exp (-(l i*(c-1))) * (a i * Real.exp (-(l i)) / l i)) ∧
    HasSum (fun n : ℕ => Hat.profile s a l ((n:ℝ)+c))
      (∑ i ∈ s, Real.exp (-(l i*(c-1))) * scale (a i) (l i)) := by
  let f := fun i (x : ℝ) => a i * Real.exp (-(l i*x))
  have h (i : ι) (hi : i ∈ s) : Integrable (f i) (volume.restrict (Set.Ioi c)) :=
    pole_integrable (a i) (hl i hi) c
  refine ⟨integrable_finset_sum s h, ?_, ?_⟩
  · refine (integral_finset_sum s h).trans (Finset.sum_congr rfl ?_)
    intro i hi
    exact pole_area (a i) (hl i hi) c
  · exact hasSum_sum (f := fun i (n : ℕ) => f i ((n:ℝ)+c))
      (a := fun i => Real.exp (-(l i*(c-1))) * scale (a i) (l i))
      (s := s) (fun i hi => samples_pole (a i) (hl i hi) c)

theorem tail (s : Finset ι) (a l : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    {α c : ℝ} (hα : ∀ i ∈ s, α ≤ l i) (hc : 1 ≤ c) :
    IntegrableOn (Hat.profile s a l) (Set.Ioi c) ∧
    Summable (fun n : ℕ => Hat.profile s a l ((n:ℝ)+c)) ∧
    (∫ x in Set.Ioi c, Hat.profile s a l x) ≤
      (∑' n : ℕ, Hat.profile s a l ((n:ℝ)+c)) ∧
    (∑' n : ℕ, Hat.profile s a l ((n:ℝ)+c)) ≤
      Real.exp (-(α*(c-1))) * (∑ i ∈ s, scale (a i) (l i)) := by
  obtain ⟨hi,e,h⟩ := exact_bank s a l hl c
  refine ⟨hi,h.summable,?_,?_⟩
  · rw [e,h.tsum_eq]
    exact Finset.sum_le_sum fun i hx => mul_le_mul_of_nonneg_left
      (one_bound (ha i hx) (hl i hx)) (Real.exp_nonneg _)
  · rw [h.tsum_eq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hx
    have hs : 0 ≤ scale (a i) (l i) :=
      div_nonneg (ha i hx) (sub_nonneg.mpr (Real.one_lt_exp_iff.mpr (hl i hx)).le)
    apply mul_le_mul_of_nonneg_right _ hs
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hα i hx) (sub_nonneg.mpr hc)))

/-- Specialize to any real starting point at least one, including k and 4k. -/
theorem mass_bound (s : Finset ι) (a l : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    {c : ℝ} (hc : 1 ≤ c) :
    (∫ x in Set.Ioi c, Hat.profile s a l x) ≤ ∑ i ∈ s, scale (a i) (l i) := by
  obtain ⟨_,_,h,g⟩ := tail s a l ha hl (α := 0) (fun i hi => (hl i hi).le) hc
  simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul] using h.trans g

#print axioms pole_integrable
#print axioms pole_area
#print axioms one_bound
#print axioms samples_pole
#print axioms exact_bank
#print axioms tail
#print axioms mass_bound
end
end Periodic.Area
