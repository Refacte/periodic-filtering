import DirectMoment
namespace Periodic.DirectGreen
noncomputable section
open Set Physical DirectMoment intervalIntegral
set_option maxHeartbeats 2300000
variable {p : ℝ → ℝ} {t x y : ℝ}

/-- The pointwise triangle loss of the unit cell can be evaluated
by a pair of truncated one-sided affine moments. -/
theorem formula (hp : Continuous p) (x y t : ℝ) :
    (1-t)*x+t*y-kernel p x y t =
    (1-t)*part p t + t*(∫ u in t..1, (1-u)*p u) := by
  have c : Continuous (fun u : ℝ => u*p u) := by fun_prop
  have h : (∫ u in t..1, (1-u)*p u) =
      (∫ u in t..1, p u) - (∫ u in t..1, u*p u) := by
    simp_rw [sub_mul,one_mul]
    exact integral_sub (hp.intervalIntegrable _ _) (c.intervalIntegrable _ _)
  have u : primitive p t + (∫ u in t..1, p u) = primitive p 1 :=
    integral_add_adjacent_intervals (hp.intervalIntegrable 0 t) (hp.intervalIntegrable t 1)
  have d : R p = part p 1 := rfl
  rw [h,← DirectMoment.split hp t,d,identity hp 1,identity hp t]
  unfold kernel
  linarith only [congrArg (fun v => t*v) u]

theorem lower (hp : Continuous p) (h : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ p u)
    (ht : t ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    (1-t)*part p t ≤ (1-t)*x+t*y-kernel p x y t := by
  rw [formula hp]
  apply le_add_of_nonneg_right
  exact mul_nonneg ht.1 (integral_nonneg ht.2 fun u hu =>
    mul_nonneg (sub_nonneg.mpr hu.2) (h u ⟨ht.1.trans hu.1,hu.2⟩))

theorem upper (hp : Continuous p) (h : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ p u)
    (ht : t ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    (1-t)*x+t*y-kernel p x y t ≤ (1-t)*R p := by
  rw [formula hp,add_comm,← le_sub_iff_add_le,← mul_sub,DirectMoment.split hp t,
      ← integral_const_mul,← integral_const_mul]
  apply integral_mono_on ht.2
    ((show Continuous (fun u => t * ((1-u)*p u)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun u => (1-t)*(u*p u)) by fun_prop).intervalIntegrable _ _)
  intro u hu
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hu.1])
    (h u ⟨ht.1.trans hu.1,hu.2⟩)

theorem initial (hp : Continuous p) (h : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ p u)
    (ht : t ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    (1-t)*x+t*y-kernel p x y t ≤ t*(∫ u in (0:ℝ)..1, p u) := by
  rw [formula hp,← integral_add_adjacent_intervals
    (hp.intervalIntegrable 0 t) (hp.intervalIntegrable t 1),mul_add]
  apply add_le_add
  · unfold part
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_mono_on ht.1
      ((show Continuous (fun u => (1-t)*(u*p u)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun u => t*p u) by fun_prop).intervalIntegrable _ _)
    intro u hu
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (h u ⟨hu.1,hu.2.trans ht.2⟩)
    linarith only [hu.2,mul_nonneg ht.1 hu.1]
  apply mul_le_mul_of_nonneg_left _ ht.1
  apply integral_mono_on ht.2
    ((show Continuous (fun u => (1-u)*p u) by fun_prop).intervalIntegrable _ _)
    (hp.intervalIntegrable _ _)
  intro u hu
  exact mul_le_of_le_one_left (h u ⟨ht.1.trans hu.1,hu.2⟩)
    (sub_le_self 1 (ht.1.trans hu.1))

#print axioms formula
#print axioms lower
#print axioms upper
#print axioms initial
end
end Periodic.DirectGreen
