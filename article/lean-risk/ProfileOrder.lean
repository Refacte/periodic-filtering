import ProfileCell
namespace Periodic.ProfileOrder
noncomputable section
open ProfileCell Frame Set
set_option maxHeartbeats 1600000

theorem mono {x y z w : ℝ} (h : x ≤ z) (g : y ≤ w) :
    a x y ≤ a z w ∧ b x y ≤ b z w := by
  have le (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      sg (K x y t) ≤ sg (K z w t) := by
    have v : K x y t ≤ K z w t := by
      rw [formula,formula]
      exact sub_le_sub (add_le_add
        (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left g ht.1)) le_rfl
    unfold sg
    split <;> split <;> linarith
  constructor
  · have hw : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id'
    exact intervalIntegral.integral_mono_on zero_le_one
      (ShapeInt.integrable (cont x y) hw _ _) (ShapeInt.integrable (cont z w) hw _ _)
      (fun t ht => mul_le_mul_of_nonneg_left (le t ht) (sub_nonneg.mpr ht.2))
  · exact intervalIntegral.integral_mono_on zero_le_one
      (ShapeInt.integrable (cont x y) continuous_id' _ _)
      (ShapeInt.integrable (cont z w) continuous_id' _ _)
      (fun t ht => mul_le_mul_of_nonneg_left (le t ht) ht.1)

theorem continuous_a {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => a (x t) (y t)) := by
  apply continuous_iff_seqContinuous.mpr
  intro s t h
  exact pass ((hx.tendsto t).comp h) ((hy.tendsto t).comp h)
    (continuous_const.sub continuous_id')

theorem continuous_b {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => b (x t) (y t)) := by
  apply continuous_iff_seqContinuous.mpr
  intro s t h
  exact pass ((hx.tendsto t).comp h) ((hy.tendsto t).comp h) continuous_id'

#print axioms mono
#print axioms continuous_a
#print axioms continuous_b
end
end Periodic.ProfileOrder
