import Separate
import Mathlib.Analysis.Calculus.Deriv.Add

namespace Periodic.Separate
noncomputable section
open Finset Filter Topology
set_option maxHeartbeats 1500000

theorem kink (b y : ℝ) :
    HasDerivWithinAt (fun t => Risk.loss (b+t*y)) (slope b y) (Set.Ioi 0) 0 := by
  have h : HasDerivAt (fun t : ℝ => b+t*y) y 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add b
  have z : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 0 := hasDerivAt_const _ _
  rcases lt_trichotomy b 0 with hb|rfl|hb
  · have hn := h.continuousAt.eventually_lt continuousAt_const
      (by simpa only [zero_mul,add_zero] using hb : b+0*y < (0:ℝ))
    rw [slope,if_pos hb]
    refine h.neg.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with t ht
      exact max_eq_left (neg_nonneg.mpr ht.le)
    · simp [Risk.loss,max_eq_left (neg_nonneg.mpr hb.le)]
  · by_cases hy : y < 0
    · simp only [slope,lt_self_iff_false,if_false,max_eq_left (neg_nonneg.mpr hy.le)]
      refine h.neg.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact max_eq_left (neg_nonneg.mpr (by rw [zero_add]; exact (mul_neg_of_pos_of_neg ht hy).le))
      · simp [Risk.loss]
    · simp only [slope,lt_self_iff_false,if_false,max_eq_right (neg_nonpos.mpr (le_of_not_gt hy))]
      refine z.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact max_eq_right (neg_nonpos.mpr (by rw [zero_add]; exact mul_nonneg (show 0 < t from ht).le (le_of_not_gt hy)))
      · simp [Risk.loss]
  · have hp := continuousAt_const.eventually_lt h.continuousAt
      (by simpa only [zero_mul,add_zero] using hb : (0:ℝ) < b+0*y)
    rw [slope,if_neg (not_lt.mpr hb.le),if_pos hb]
    refine z.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with t ht
      exact max_eq_right (neg_nonpos.mpr ht.le)
    · simp [Risk.loss,max_eq_right (neg_nonpos.mpr hb.le)]

theorem direction (m : ℕ) (b y : ℕ → ℝ) (D : ℝ) {f : ℝ → ℝ} {g : ℝ}
    (hf : HasDerivAt f g 0)
    (h : ∀ t : ℝ, 0 < t → f 0 + D * (∑ i ∈ range m, Risk.loss (b i)) ≤
      f t + D * (∑ i ∈ range m, Risk.loss (b i + t*y i))) :
    0 ≤ g + D * (∑ i ∈ range m, slope (b i) (y i)) := by
  have hp : HasDerivWithinAt (fun t => ∑ i ∈ range m, Risk.loss (b i + t*y i))
      (∑ i ∈ range m, slope (b i) (y i)) (Set.Ioi 0) 0 :=
    HasDerivWithinAt.fun_sum (A:=fun i t => Risk.loss (b i + t*y i)) (fun i _ => kink (b i) (y i))
  have hr := hf.hasDerivWithinAt.fun_add (hp.const_mul D)
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
    (show (0:ℝ) ∉ Set.Ioi 0 by simp)).mp hr)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field,sub_zero]
  apply div_nonneg _ (show 0 < t from ht).le
  simp only [zero_mul,add_zero]
  exact sub_nonneg.mpr (h t ht)

#print axioms kink
#print axioms direction
end
end Periodic.Separate
