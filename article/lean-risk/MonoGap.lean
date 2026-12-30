import FiniteDual

namespace Periodic.MonoGap
noncomputable section
open Grid Frame FiniteDual

set_option maxHeartbeats 2400000
variable {a b d D : ℝ}

def middle (a b t : ℝ) := (t-a)*(t-2+b)/2
def integral (a b ε : ℝ) := ∫ t in (0:ℝ)..1, |middle a b t - ε*t|

theorem norm_decrease (ha : a ≤ 1) (hb : b ≤ 1) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ a) :
    integral a b (((2-a-b)/2)*s) - integral a b 0 ≤ -(((2-a-b)/2)*s)*((a-s)^2-1/2) := by
  let r := a-s
  let e := ((2-a-b)/2)*s
  let f := fun t => |middle a b t-e*t|
  let g := fun t => |middle a b t-0*t|
  let w := fun t : ℝ => e*t
  have h0 : 0 ≤ r := sub_nonneg.mpr hs'
  have h1 : r ≤ 1 := by unfold r; linarith
  have hh : 0 ≤ (2-a-b)/2 := by linarith
  have he : 0 ≤ e := mul_nonneg hh hs
  have hf : Continuous f := by unfold f middle; fun_prop
  have hg : Continuous g := by unfold g middle; fun_prop
  have hw : Continuous w := continuous_const.mul continuous_id'
  have hr (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) r) : e*t ≤ middle a b t := by
    have h₁ : 0 ≤ a-s-t := by unfold r at ht;linarith [ht.2]
    have h₂ : 0 ≤ 2-a-b := by linarith
    apply (mul_le_of_le_one_right he (ht.2.trans h1)).trans
    unfold e middle
    linarith only [sq_nonneg (a-t),mul_nonneg h₁ h₂]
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
    have H := abs_sub (middle a b t) (e*t)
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

theorem trial (ha : a ≤ 1) (hb : b ≤ 1) (hla : 0 ≤ a) (hlb : 0 ≤ b) (hd : d ≤ 1/16) (hD : 0 ≤ D) (hs : D < d)
    (eq : a^2 + b^2 = 1+2*d) :
    let e := (2-a-b)/2*((d-D)/3)
    integral a b e + integral b a e + 2*D*e + (2-a-b)*(d-D)^2/6 ≤
    integral a b 0 + integral b a 0 := by
  dsimp only
  let s := (d-D)/3
  have hp : 0 ≤ s := by unfold s; linarith
  have hsum : a+b ≤ 3/2 := by nlinarith [sq_nonneg (a-b)]
  have hpa : d ≤ a := by
    by_contra! h
    nlinarith [mul_self_le_mul_self hlb hb,mul_self_le_mul_self hla ha]
  have hpb : d ≤ b := by
    by_contra! h
    nlinarith [mul_self_le_mul_self hlb hb,mul_self_le_mul_self hla ha]
  have hn : (a-s)^2 + (b-s)^2 - 1 ≥ D+d := by
    have ht : 3*s = d-D := by unfold s;ring
    nlinarith [mul_le_mul_of_nonneg_right hsum hp]
  have hleft := norm_decrease ha hb hp (show s ≤ a by unfold s; linarith)
  have hright := norm_decrease hb ha hp (show s ≤ b by unfold s; linarith)
  have h := mul_le_mul_of_nonneg_left hn (mul_nonneg (show 0 ≤ (2-a-b)/2 by linarith) hp)
  rw [show 2-b-a = 2-a-b by ring] at hright
  unfold s at *
  linarith only [hleft,hright,h]

variable {P : Physical.Cells} {x z : Path} {ε : ℝ}

/-- Only the central pair of kernels and the signs of the five taps are prescribed. -/
structure Central (P : Physical.Cells) (x : Path) (a b : ℝ) : Prop where
  left : ∀ t ∈ Set.Icc (0:ℝ) 1, Physical.kernel (P 1) (x 1) (x 2) t = middle a b t
  right : ∀ t ∈ Set.Icc (0:ℝ) 1, Physical.kernel (P 2) (x 2) (x 3) t = middle b a (1-t)
  taps : ∀ i ≤ 4, 0 ≤ Frame.tap P 4 x i

def move (x : Path) (ε : ℝ) : Path := fun i => x i - if i = 2 then ε else 0

theorem admits (hx : Quartic.admits 4 x) (ε : ℝ) : Quartic.admits 4 (move x ε) := by
  refine ⟨by simp [move,hx.1],?_⟩
  intro i hi
  simp [move,hx.2 i hi,show i ≠ 2 by omega]

theorem left_cell (v : Central P x a b) (ε : ℝ) :
    Physical.cost P (move x ε) 1 = integral a b ε := by
  unfold Physical.cost integral
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  apply congrArg abs
  rw [← v.left t ht]
  norm_num [move,Physical.kernel]
  ring

theorem right_cell (v : Central P x a b) (ε : ℝ) :
    Physical.cost P (move x ε) 2 = integral b a ε := by
  have e := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1)
    (fun t => |middle b a t - ε*t|) 1
  rw [sub_self,sub_zero] at e
  refine Eq.trans ?_ e
  unfold Physical.cost
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  apply congrArg abs
  rw [← v.right t ht]
  norm_num [move,Physical.kernel]
  ring

theorem smooth (v : Central P x a b) (ε : ℝ) :
    Frame.smooth P 4 (move x ε) =
      Physical.cost P x 0 + integral a b ε + integral b a ε + Physical.cost P x 3 := by
  have he : Physical.cost P (move x ε) 0 = Physical.cost P x 0 := by
    simp [Physical.cost,move]
  have he' : Physical.cost P (move x ε) 3 = Physical.cost P x 3 := by
    norm_num [Physical.cost,move]
  norm_num [Frame.smooth,Finset.sum_range_succ,left_cell v,right_cell v,he,he']

theorem penalty (v : Central P x a b) (he : 0 ≤ ε) :
    ∑ i ∈ Finset.range (4+1), Risk.loss (Frame.tap P 4 (move x ε) i) ≤ 2 * ε := by
  have center : -(2*ε) ≤ Frame.tap P 4 (move x ε) 2 := by
    have ht := v.taps 2 (by decide)
    norm_num [Frame.tap,move] at ht ⊢
    linarith
  have hz (i : ℕ) (hi : i ≤ 4) (hne : i ≠ 2) : 0 ≤ Frame.tap P 4 (move x ε) i := by
    apply (v.taps i hi).trans
    unfold Frame.tap
    apply add_le_add
    · by_cases h : i < 4
      · rw [if_pos h,if_pos h,move,move,if_neg hne]
        split <;> linarith
      · rw [if_neg h,if_neg h]
    · by_cases h : 0 < i
      · rw [if_pos h,if_pos h,move,move,if_neg hne]
        split <;> linarith
      · rw [if_neg h,if_neg h]
  rw [Finset.sum_eq_single_of_mem 2 (by decide) (fun i hi hne => ?_)]
  · exact max_le (by linarith) (by positivity)
  · rw [Risk.loss,max_eq_right (neg_nonpos.mpr (hz i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne))]

theorem decrease (v : Central P x a b) (ha : a ≤ 1) (hb : b ≤ 1) (hla : 0 ≤ a)
    (hlb : 0 ≤ b) (hd : d ≤ 1/16) (hD : 0 ≤ D) (hs : D < d)
    (eq : a^2 + b^2 = 1+2*d) :
    J P 4 D (move x ((2-a-b)/2*((d-D)/3))) + (2-a-b)*(d-D)^2/6 ≤ J P 4 d x := by
  have he : 0 ≤ (2-a-b)/2*((d-D)/3) := mul_nonneg (by linarith) (by linarith)
  have h0 : move x 0 = x := by ext i; simp [move]
  have e := smooth v 0
  rw [h0] at e
  have z0 : ∑ i ∈ Finset.range (4+1), Risk.loss (Frame.tap P 4 x i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact max_eq_right (neg_nonpos.mpr (v.taps i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  rw [J,J,smooth v,e,z0]
  linarith only [mul_le_mul_of_nonneg_left (penalty v he) hD,trial ha hb hla hlb hd hD hs eq]

/-- Width separation on the actual global signal supremum. -/
theorem gap {p : ℝ → ℝ} (hp : Continuous p) (hq : ∀ t ∈ Set.Ioo (0:ℝ) 4, 0 < p t)
    (g : Stationary (Physical.cells p) 4 d x z) (v : Central (Physical.cells p) x a b)
    (ha : a ≤ 1) (hb : b ≤ 1) (hla : 0 ≤ a)
    (hlb : 0 ≤ b) (hd : d ≤ 1/16) (hD : 0 ≤ D) (hs : D < d)
    (eq : a^2 + b^2 = 1+2*d) :
    optimum p 4 D + (2-a-b)*(d-D)^2/6 ≤ optimum p 4 d := by
  have hq' : ∀ t ∈ Set.Ioo (0:ℝ) ((4:ℕ):ℝ), 0 < p t := by
    rw [show ((4:ℕ):ℝ) = 4 by norm_num]
    exact hq
  obtain ⟨_,_,_,_,_,_,_,h₁⟩ := strong (by decide : 1 ≤ (4:ℕ)) hp hq' hD
  obtain ⟨_,_,hr,_,hm⟩ := h₁ D (min_le_left _ _) le_rfl
  obtain ⟨w,_,hw,_,_,_,_,h₂⟩ := strong (by decide : 1 ≤ (4:ℕ)) hp hq' (hD.trans hs.le)
  obtain ⟨_,_,hl,_,_⟩ := h₂ d (min_le_left _ _) le_rfl
  unfold optimum
  rw [hr.csSup_eq,hl.csSup_eq]
  refine le_trans ?_ (Dual.minimal (by decide) (continuous_cells hp 4) (Cutoff.positive hq') g w hw)
  exact le_trans (add_le_add_left (hm _ (admits g.ends _)) _) (decrease v ha hb hla hlb hd hD hs eq)

#print axioms norm_decrease
#print axioms trial
#print axioms admits
#print axioms left_cell
#print axioms right_cell
#print axioms smooth
#print axioms penalty
#print axioms decrease
#print axioms gap
end
end Periodic.MonoGap
