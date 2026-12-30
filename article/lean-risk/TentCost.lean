import Local

namespace Periodic.TentCost
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1600000

def tent (x w t : ℝ) := max 0 (w-|t-x|)

theorem smooth (x w : ℝ) : Continuous (tent x w) :=
  continuous_const.max (continuous_const.sub (continuous_id'.sub continuous_const).abs)

theorem off (x w : ℝ) : ∀ t ∉ Icc (x-w) (x+w), tent x w t = 0 := by
  intro t ht
  apply max_eq_left
  by_contra! a
  rcases abs_lt.mp (sub_pos.mp a) with ⟨h,g⟩
  exact ht ⟨by linarith,by linarith⟩

theorem finite (x w : ℝ) : Integrable (tent x w) volume := by
  have s : Function.support (tent x w) ⊆ Icc (x-w) (x+w) := by
    intro t ht
    by_contra h
    exact ht (off x w t h)
  exact (integrableOn_iff_integrable_of_support_subset s).mp (smooth x w).integrableOn_Icc

theorem area (x w : ℝ) (hw : 0 ≤ w) : (∫ t, tent x w t) = w^2 := by
  have l : x-w ≤ x := sub_le_self _ hw
  have r : x ≤ x+w := le_add_of_nonneg_right hw
  have il := (smooth x w).intervalIntegrable (μ := volume) (x-w) x
  have ir := (smooth x w).intervalIntegrable (μ := volume) x (x+w)
  have left : (∫ t in x-w..x, tent x w t) = ∫ t in x-w..x, (w-x)+t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le l]
    intro t ht
    change max 0 (w-|t-x|) = w-x+t
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),max_eq_right (by linarith [ht.1])]
    ring
  have right : (∫ t in x..x+w, tent x w t) = ∫ t in x..x+w, (w+x)-t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le r]
    intro t ht
    change max 0 (w-|t-x|) = w+x-t
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1),max_eq_right (by linarith [ht.2])]
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (off x w),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (l.trans r),
    ← intervalIntegral.integral_add_adjacent_intervals il ir,left,right,
    intervalIntegral.integral_add intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    integral_id,integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  ring

theorem cap (x w : ℝ) (hw : 0 ≤ w) (S : Set ℝ) : (∫ t in S, tent x w t) ≤ w^2 := by
  rw [← area x w hw]
  apply setIntegral_le_integral (finite x w)
  exact Filter.Eventually.of_forall fun _ => le_max_left _ _

theorem cost {S : Set ℝ} (m : MeasurableSet S) (s : S ⊆ Icc (0:ℝ) 1)
    (l r : ℝ) :
    (volume.real S)^2 / 8 ≤ ∫ t in S, min |t-l| |t-r| := by
  let w := volume.real S / 4
  have hw : 0 ≤ w := div_nonneg measureReal_nonneg (by norm_num)
  have i : IntegrableOn (fun _ => w) S volume :=
    (continuous_const.integrableOn_Icc).mono_set s
  have j := (finite l w).integrableOn (s := S)
  have k := (finite r w).integrableOn (s := S)
  have fc : Continuous (fun t => min |t-l| |t-r|) :=
    (continuous_id'.sub continuous_const).abs.min (continuous_id'.sub continuous_const).abs
  have h : (∫ t in S, w-tent l w t-tent r w t) ≤ ∫ t in S, min |t-l| |t-r| := by
    apply setIntegral_mono_on ((i.sub j).sub k) (fc.integrableOn_Icc.mono_set s) m
    intro t _
    change w-tent l w t-tent r w t ≤ min |t-l| |t-r|
    unfold tent
    apply le_min
    · linarith only [le_max_right 0 (w-|t-l|),le_max_left 0 (w-|t-r|)]
    · linarith only [le_max_left 0 (w-|t-l|),le_max_right 0 (w-|t-r|)]
  have q : Integrable (fun x => w-tent l w x) (volume.restrict S) := i.sub j
  rw [integral_sub q k, integral_sub i j, setIntegral_const,smul_eq_mul] at h
  have left := cap l w hw S
  have right := cap r w hw S
  unfold w at h left right
  linarith only [h,left,right]

#print axioms smooth
#print axioms off
#print axioms finite
#print axioms area
#print axioms cap
#print axioms cost
end
end Periodic.TentCost
