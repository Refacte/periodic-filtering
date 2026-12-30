import SharpGrid

namespace Periodic.SharpCost
noncomputable section
open Cubic Grid Frame Physical
set_option maxHeartbeats 2400000
variable {δ D ε : ℝ}

def integral (δ ε : ℝ) := ∫ t in (0:ℝ)..1, |middle δ t - ε*t|
def y (δ ε : ℝ) : Path := fun i => x δ i - if i = 2 then ε else 0

theorem norm_decrease (hd : valid δ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ a δ) :
    integral δ (h δ*s) - integral δ 0 ≤ -(h δ*s)*((a δ-s)^2-1/2) := by
  let r := a δ-s
  let e := h δ*s
  let f := fun t => |middle δ t-e*t|
  let g := fun t => |middle δ t-0*t|
  let w := fun t : ℝ => e*t
  have h0 : 0 ≤ r := sub_nonneg.mpr hs'
  have h1 : r ≤ 1 := by unfold r; linarith [(bounds hd).2.1]
  have hh : 0 < h δ := by linarith [(bounds hd).2.2.1]
  have he : 0 ≤ e := mul_nonneg hh.le hs
  have hf : Continuous f := by unfold f middle; fun_prop
  have hg : Continuous g := by unfold g middle; fun_prop
  have hw : Continuous w := continuous_const.mul continuous_id'
  have hr (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) r) : e*t ≤ middle δ t := by
    have ha : h δ + s ≤ 1-t := by unfold h; unfold r at ht; linarith [ht.2]
    have hb := pow_le_pow_left₀ (add_nonneg hh.le hs) ha 2
    apply (mul_le_of_le_one_right he (ht.2.trans h1)).trans
    unfold e middle
    nlinarith only [hb,sq_nonneg s]
  have q : (∫ t in (0:ℝ)..r, f t - g t) ≤ ∫ t in (0:ℝ)..r, -w t := by
    apply intervalIntegral.integral_mono_on h0 ((hf.sub hg).intervalIntegrable _ _)
      (hw.neg.intervalIntegrable _ _)
    intro t ht
    have hv := hr t ht
    unfold f g w
    rw [abs_of_nonneg (sub_nonneg.mpr hv),zero_mul,sub_zero,
      abs_of_nonneg ((mul_nonneg he ht.1).trans hv)]
    linarith
  have q' : (∫ t in r..1, f t - g t) ≤ ∫ t in r..1, w t := by
    apply intervalIntegral.integral_mono_on h1 ((hf.sub hg).intervalIntegrable _ _)
      (hw.intervalIntegrable _ _)
    intro t ht
    unfold f g w
    rw [zero_mul,sub_zero]
    have H := abs_sub (middle δ t) (e*t)
    rw [abs_of_nonneg (mul_nonneg he (h0.trans ht.1))] at H
    linarith
  have Q := add_le_add q q'
  rw [intervalIntegral.integral_add_adjacent_intervals ((hf.sub hg).intervalIntegrable _ _)
      ((hf.sub hg).intervalIntegrable _ _),
      intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      intervalIntegral.integral_neg] at Q
  have I (u v : ℝ) : (∫ t in u..v, w t) = (v^2-u^2)/2*e := by
    have H := Local.line_int 0 e u v
    simp only [Local.line,mul_zero,zero_add,sub_zero] at H
    simpa only [w, mul_comm _ e] using H
  rw [I,I] at Q
  apply Q.trans_eq
  unfold r e
  ring

theorem feasible (δ ε : ℝ) : Quartic.admits 4 (y δ ε) := by
  refine ⟨by simp [y,x],?_⟩
  intro i hi
  simp only [y,x,if_neg (show ¬(i=1 ∨ i=3) by omega),if_neg (show i≠2 by omega),sub_zero]

theorem left_cell (δ ε : ℝ) :
    Physical.cost (p δ) (y δ ε) 1 = integral δ ε := by
  unfold Physical.cost integral
  apply intervalIntegral.integral_congr
  intro t _
  apply congrArg abs
  norm_num [y,x,p,form,middle,C]
  ring

theorem right_cell (δ ε : ℝ) :
    Physical.cost (p δ) (y δ ε) 2 = integral δ ε := by
  have e := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1)
    (fun t => |middle δ t - ε*t|) 1
  rw [sub_self,sub_zero] at e
  refine Eq.trans ?_ e
  unfold Physical.cost
  apply intervalIntegral.integral_congr
  intro t _
  apply congrArg abs
  norm_num [y,x,p,form,middle,C]
  ring

theorem cost (δ ε : ℝ) :
    Frame.smooth (p δ) 4 (y δ ε) =
      Physical.cost (p δ) (x δ) 0 + 2*integral δ ε + Physical.cost (p δ) (x δ) 3 := by
  have he : Physical.cost (p δ) (y δ ε) 0 = Physical.cost (p δ) (x δ) 0 := by
    simp [Physical.cost,y]
  have he' : Physical.cost (p δ) (y δ ε) 3 = Physical.cost (p δ) (x δ) 3 := by
    norm_num [Physical.cost,y]
  norm_num [Frame.smooth,Finset.sum_range_succ,left_cell,right_cell,he,he']
  ring

theorem toll (hd : valid δ) (he : 0 ≤ ε) :
    ∑ i ∈ Finset.range (4+1), Risk.loss (Frame.tap (p δ) 4 (y δ ε) i) = 2 * ε := by
  have center : Frame.tap (p δ) 4 (y δ ε) 2 = -(2*ε) := by
    have ht := (SharpGrid.taps δ).2.2.1
    norm_num [Frame.tap,y] at ht ⊢
    linarith
  have hz (i : ℕ) (hi : i ≤ 4) (hne : i ≠ 2) : 0 ≤ Frame.tap (p δ) 4 (y δ ε) i := by
    apply (SharpGrid.all_taps hd i hi).trans
    unfold Frame.tap
    apply add_le_add
    · by_cases h : i < 4
      · rw [if_pos h,if_pos h,y,y,if_neg hne]
        split <;> linarith
      · rw [if_neg h,if_neg h]
    · by_cases h : 0 < i
      · rw [if_pos h,if_pos h,y,y,if_neg hne]
        split <;> linarith
      · rw [if_neg h,if_neg h]
  rw [Finset.sum_eq_single_of_mem 2 (by decide) (fun i hi hne => ?_)]
  · rw [center,Risk.loss,neg_neg,max_eq_left (by positivity)]
  · rw [Risk.loss,max_eq_right (neg_nonpos.mpr (hz i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne))]

theorem exact (hd : valid δ) (he : 0 ≤ ε) (D : ℝ) :
    J (p δ) 4 D (y δ ε) =
      Physical.cost (p δ) (x δ) 0 + 2*integral δ ε + Physical.cost (p δ) (x δ) 3 +
      D * (2 * ε) := by
  rw [Frame.J,cost,toll hd he]

theorem trial (hd : valid δ) {D : ℝ} (hD : 0 ≤ D) (hs : D < depth δ) (d : ℝ) :
    J (p δ) 4 D (y δ (h δ*((depth δ-D)/3))) + h δ * (depth δ-D)^2/3 ≤
      J (p δ) 4 d (x δ) := by
  let s := (depth δ-D)/3
  have hp := (depth_bounds hd).2.2
  have ha := (bounds hd).1
  have hb := (bounds hd).2.1
  have hh := (bounds hd).2.2.1
  have hz : 0 ≤ s := by unfold s;linarith
  have hu : s ≤ a δ := by unfold s;linarith
  have he : 0 ≤ h δ*s := mul_nonneg (by linarith) hz
  have h0 : y δ 0 = x δ := by ext i; simp [y]
  have e := exact hd (le_refl (0:ℝ)) d
  rw [h0] at e
  rw [exact hd he,e]
  have hm : (depth δ + D)/2 ≤ (a δ-s)^2 - 1/2 := by
    have ht : D = depth δ - 3*s := by unfold s;ring
    rw [ht]
    unfold depth
    nlinarith [mul_le_mul_of_nonneg_right hb.le hz,sq_nonneg s]
  have hv := (norm_decrease hd hz hu).trans (mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr he))
  change _ + 2 * integral δ (h δ*s) + _ + D * (2 * (h δ*s)) + _ ≤ _
  unfold s at *
  linarith only [hv]

#print axioms norm_decrease
#print axioms feasible
#print axioms left_cell
#print axioms right_cell
#print axioms cost
#print axioms toll
#print axioms exact
#print axioms trial
end
end Periodic.SharpCost
