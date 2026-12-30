import ProfileCell
namespace Periodic.ProfileStep
noncomputable section
open ProfileCell MeasureTheory Set Frame
set_option maxHeartbeats 2000000

theorem triangle {x y z w : ℝ} (h : loss x y z w = 0) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ K x y t ∧ 0 ≤ K z w t ∨ K x y t ≤ 0 ∧ K z w t ≤ 0 := by
  let f := fun s => |K x y s| + |K z w s| - |K x y s + K z w s|
  have hf : Continuous f := ((cont x y).abs.add (cont z w).abs).sub ((cont x y).add (cont z w)).abs
  have hi : IntervalIntegrable (density x y z w) volume 0 1 := by
    unfold density
    simp only [mul_sub]
    exact (ShapeInt.integrable (cont x y) ((cont x y).sub (cont z w)) _ _).sub
      (ShapeInt.integrable (cont z w) ((cont x y).sub (cont z w)) _ _)
  have hl : (∫ s in (0:ℝ)..1, f s) ≤ 0 := by
    apply le_trans _ ((integral x y z w).trans h).le
    apply intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable _ _) hi
    intro s _
    unfold density f sg
    generalize K x y s = u
    generalize K z w s = v
    by_cases hu : u < 0
    · rw [if_pos hu,abs_of_neg hu]
      by_cases hv : v < 0
      · rw [if_pos hv,abs_of_neg hv,abs_of_neg (add_neg hu hv)]
        linarith
      · rw [if_neg hv,abs_of_nonneg (le_of_not_gt hv)]
        linarith [abs_nonneg (u+v)]
    · rw [if_neg hu,abs_of_nonneg (le_of_not_gt hu)]
      by_cases hv : v < 0
      · rw [if_pos hv,abs_of_neg hv]
        linarith [abs_nonneg (u+v)]
      · rw [if_neg hv,abs_of_nonneg (le_of_not_gt hv),abs_of_nonneg (add_nonneg (le_of_not_gt hu) (le_of_not_gt hv))]
        linarith
  apply (abs_add_eq_add_abs_iff _ _).mp
  by_contra he
  have hp := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (continuousOn_const (c:=(0:ℝ))) hf.continuousOn
    (fun s _ => sub_nonneg.mpr (abs_add_le _ _))
    ⟨t,ht,sub_pos.mpr (lt_of_le_of_ne (abs_add_le _ _) he)⟩
  rw [intervalIntegral.integral_const,smul_zero] at hp
  exact hl.not_gt hp

theorem step {x y w : ℝ} (h : loss x y x w = 0) (hx : 0 < x)
    (hu : x < 1/4) (hv : y < 1/4) : y = w := by
  have h₀ : 0 < K x y 0 + K x w 0 := by rw [formula,formula];linarith
  have h₁ : K x y (1/2) < 0 := by rw [formula];linarith
  have h₂ : K x y (1/2) + K x w (1/2) < 0 := by
    rcases triangle h (1/2) (by constructor <;> norm_num) with v|v <;>linarith
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1/2)
    ((cont x y).add (cont x w)).continuousOn
    (show (0:ℝ) ∈ Ioo (K x y (1/2) + K x w (1/2)) (K x y 0 + K x w 0) from ⟨h₂,h₀⟩)
  change K x y t + K x w t = 0 at ht'
  have same : K x y t = K x w t := by
    rcases triangle h t ⟨ht.1.le,ht.2.le.trans (by norm_num)⟩ with v|v <;> linarith
  rw [formula,formula] at same
  exact mul_left_cancel₀ ht.1.ne' (by linarith only [same])

#print axioms triangle
#print axioms step
end
end Periodic.ProfileStep
