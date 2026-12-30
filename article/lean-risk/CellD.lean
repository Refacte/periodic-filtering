import Frame
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

namespace Periodic.CellD
noncomputable section
open Frame MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1600000

theorem point (x v : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun r : ℝ => |x + r*v|) (v * sg x) 0 := by
  have h : HasDerivAt (fun r : ℝ => x + r*v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add x
  rcases hx.lt_or_gt with h'|h'
  · rw [sg,if_pos h',mul_neg_one]
    apply h.neg.congr_of_eventuallyEq
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds
      (show x + (0:ℝ)*v < 0 by simpa using h'))] with r hr
    exact abs_of_neg hr
  · rw [sg,if_neg h'.not_gt,mul_one]
    apply h.congr_of_eventuallyEq
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds
      (show 0 < x + (0:ℝ)*v by simpa using h'))] with r hr
    exact abs_of_pos hr

/-- The absolute value can have corners for nearby parameters. Only
at parameter zero is an almost-everywhere derivative needed. -/
theorem directional {f v : ℝ → ℝ} (hf : Continuous f) (hv : Continuous v)
    (hn : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc (0:ℝ) 1), f t ≠ 0) :
    IntervalIntegrable (fun t => v t * sg (f t)) volume 0 1 ∧
    HasDerivAt (fun r : ℝ => ∫ t in (0:ℝ)..1, |f t + r*v t|)
      (∫ t in (0:ℝ)..1, v t * sg (f t)) 0 := by
  have hc (r : ℝ) : Continuous (fun t => |f t + r*v t|) :=
    (hf.add (continuous_const.mul hv)).abs
  have hm : Measurable (fun t => sg (f t)) :=
    Measurable.ite (measurableSet_lt hf.measurable measurable_const) measurable_const measurable_const
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (F:=fun r t : ℝ => |f t + r*v t|) (F':=fun t => v t * sg (f t))
    (bound:=v) (s:=Set.univ) univ_mem (Eventually.of_forall fun r => (hc r).aestronglyMeasurable)
    ((hc 0).intervalIntegrable _ _) ((hv.measurable.mul hm).aestronglyMeasurable)
    ?_ (hv.intervalIntegrable _ _) ?_
  · filter_upwards with t
    intro _
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    simp only [Real.dist_eq,Real.coe_nnabs]
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    rw [show f t + x*v t - (f t + y*v t) = v t * (x-y) by ring,abs_mul]
  · rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1), ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hn] with t ht
    exact point (f t) (v t) ht

theorem change {p : ℝ → ℝ} (hp : Continuous p) (x y u v : ℝ)
    (hne : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc (0:ℝ) 1), Physical.kernel p x y t ≠ 0) :
    HasDerivAt (fun r => ∫ t in (0:ℝ)..1, |Physical.kernel p (x+r*u) (y+r*v) t|)
      (left p x y * u + right p x y * v) 0 := by
  let f := Physical.kernel p x y
  have hf : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (Physical.kernel_deriv hp x y t).continuousAt
  have hl := (directional hf (v:=fun t => 1-t) (continuous_const.sub continuous_id') hne).1
  have hr := (directional hf (v:=fun t => t) continuous_id' hne).1
  have h := (directional hf (Local.line_cont u v) hne).2
  have he : (∫ t in (0:ℝ)..1, Local.line u v t * sg (f t)) =
      left p x y * u + right p x y * v := by
    change _ = (∫ t in (0:ℝ)..1, (1-t) * sg (f t)) * u + (∫ t in (0:ℝ)..1, t * sg (f t)) * v
    rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add (hl.mul_const u) (hr.mul_const v)]
    apply intervalIntegral.integral_congr
    intro t _
    unfold Local.line
    ring
  rw [he] at h
  convert h using 1
  funext r
  apply intervalIntegral.integral_congr
  intro t _
  apply congrArg abs
  unfold f Physical.kernel Local.line
  ring

#print axioms point
#print axioms directional
#print axioms change
end
end Periodic.CellD
