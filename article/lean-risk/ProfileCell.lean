import UniDirect
namespace Periodic.ProfileCell
noncomputable section
open Frame Physical MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 2000000

def curvature (_ : ℝ) : ℝ := 2
def K := kernel curvature
def a := left curvature
def b := right curvature
def loss (x y z w : ℝ) := (x-z)*(a x y-a z w)+(y-w)*(b x y-b z w)
def density (x y z w t : ℝ) :=
  (K x y t - K z w t)*(sg (K x y t) - sg (K z w t))

theorem formula (x y t : ℝ) : K x y t = (1-t)*x+t*y-t*(1-t) := by
  have h : primitive curvature = fun s => s*2 := by
    ext s
    unfold primitive curvature
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  unfold K kernel
  rw [h]
  unfold primitive
  rw [intervalIntegral.integral_mul_const,integral_id,
    intervalIntegral.integral_mul_const,integral_id]
  ring

theorem cont (x y : ℝ) : Continuous (K x y) := by
  simp only [show K x y = fun t => (1-t)*x+t*y-t*(1-t) from funext (formula x y)]
  fun_prop

theorem integral (x y z w : ℝ) :
    (∫ t in (0:ℝ)..1, density x y z w t) = loss x y z w := by
  have h (u v : ℝ) :
      (∫ t in (0:ℝ)..1, (K x y t - K z w t)*sg (K u v t)) =
      (x-z)*a u v + (y-w)*b u v := by
    unfold a b left right L R
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro t _
      change (K x y t-K z w t)*sg (K u v t) =
        (x-z)*((1-t)*sg (K u v t))+(y-w)*(t*sg (K u v t))
      rw [formula,formula]
      ring
    · exact (ShapeInt.integrable (cont u v) (continuous_const.sub continuous_id') _ _).const_mul _
    · exact (ShapeInt.integrable (cont u v) continuous_id' _ _).const_mul _
  unfold density
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub
    (ShapeInt.integrable (cont x y) ((cont x y).sub (cont z w)) _ _)
    (ShapeInt.integrable (cont z w) ((cont x y).sub (cont z w)) _ _),h,h,loss]
  ring

theorem nonneg (x y z w t : ℝ) : 0 ≤ density x y z w t := by
  unfold density sg
  split <;> split <;> linarith

theorem positive (x y z w : ℝ) : 0 ≤ loss x y z w := by
  rw [← integral]
  exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => nonneg _ _ _ _ t)

theorem zero {x y z w : ℝ} (h : loss x y z w = 0) : a x y = a z w ∧ b x y = b z w := by
  have hi : IntervalIntegrable (density x y z w) volume 0 1 := by
    unfold density
    simp only [mul_sub]
    exact (ShapeInt.integrable (cont x y) ((cont x y).sub (cont z w)) _ _).sub
      (ShapeInt.integrable (cont z w) ((cont x y).sub (cont z w)) _ _)
  rw [← integral,intervalIntegral.integral_of_le zero_le_one] at h
  have hu : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (0:ℝ) 1), density x y z w t = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (nonneg x y z w)) hi.1).mp h
  have hs : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (0:ℝ) 1), sg (K x y t) = sg (K z w t) := by
    filter_upwards [hu] with t ht
    unfold density at ht
    rcases mul_eq_zero.mp ht with e|e
    · exact congrArg sg (sub_eq_zero.mp e)
    · exact sub_eq_zero.mp e
  constructor <;> apply intervalIntegral.integral_congr_ae_restrict <;>
    rw [uIoc_of_le zero_le_one] <;> filter_upwards [hs] with t ht <;>
    exact congrArg (fun r => _ * r) ht

theorem pass {X Y : ℕ → ℝ} {x y : ℝ}
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y))
    {w : ℝ → ℝ} (hw : Continuous w) :
    Tendsto (fun n => ∫ t in (0:ℝ)..1, w t * sg (K (X n) (Y n) t)) atTop
    (𝓝 (∫ t in (0:ℝ)..1, w t * sg (K x y t))) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t => |w t|)
  · exact Eventually.of_forall fun n =>
      (ShapeInt.integrable (cont (X n) (Y n)) hw 0 1).1.aestronglyMeasurable
  · filter_upwards with n
    filter_upwards with t
    simp only [Real.norm_eq_abs,abs_mul,sg]
    split <;> simp
  · exact (hw.abs.intervalIntegrable _ _).1
  · have hp : Continuous curvature := continuous_const
    have hq : ∀ t ∈ Ioo (0:ℝ) 1, 0 < curvature t := fun _ _ => by unfold curvature; norm_num
    filter_upwards [ShapeCore.nonzero hp hq x y] with t ht
    have v : Tendsto (fun n => K (X n) (Y n) t) atTop (𝓝 (K x y t)) := by
      simp only [formula]
      exact ((hx.const_mul _).add (hy.const_mul _)).sub_const _
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne (show K x y t ≠ 0 from ht) with hl|hr
    · filter_upwards [v.eventually (gt_mem_nhds hl)] with n e
      rw [sg,sg,if_pos hl,if_pos e]
    · filter_upwards [v.eventually (lt_mem_nhds hr)] with n e
      rw [sg,sg,if_neg hr.not_gt,if_neg e.not_gt]

#print axioms formula
#print axioms cont
#print axioms integral
#print axioms nonneg
#print axioms positive
#print axioms zero
#print axioms pass
end
end Periodic.ProfileCell
