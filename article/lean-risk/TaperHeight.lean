import Tail

namespace Periodic.TaperHeight
noncomputable section
open Grid Frame ShapeInt Set MeasureTheory
set_option maxHeartbeats 1800000

variable {K p : ℝ → ℝ} {q u v : ℝ}

/-- A dual linear bound in place of sorting the negative set by length.
The weight 25t − 11 changes sign at 11/25. On the last three tenths
the prescribed positive sign fixes the integral. -/
theorem weighted (hk : Continuous K) (h : ∀ t ∈ Icc (0.70:ℝ) 1, 0 ≤ K t) :
    -0.19 ≤ ∫ t in (0:ℝ)..1, Local.line (-11) 14 t * sg (K t) := by
  have hw := Local.line_cont (-11) 14
  have hi := ShapeInt.integrable hk hw
  have a : (∫ t in (0:ℝ)..0.44, Local.line (-11) 14 t) ≤
      ∫ t in (0:ℝ)..0.44, Local.line (-11) 14 t * sg (K t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hw.intervalIntegrable _ _) (hi _ _)
    intro t ht
    unfold sg Local.line
    split <;> linarith [ht.2]
  have b : (∫ t in (0.44:ℝ)..0.70, -Local.line (-11) 14 t) ≤
      ∫ t in (0.44:ℝ)..0.70, Local.line (-11) 14 t * sg (K t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hw.neg.intervalIntegrable _ _) (hi _ _)
    intro t ht
    unfold sg Local.line
    split <;> linarith [ht.1]
  have e := ShapeInt.constant (K:=K) (by norm_num : (0.70:ℝ) ≤ 1) 1
    (fun t ht => if_neg (not_lt.mpr (h t (Ioo_subset_Icc_self ht)))) (-11) 14
  rw [Local.line_int] at a
  rw [intervalIntegral.integral_neg,Local.line_int] at b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 0.70) (hi 0.70 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 0.44) (hi 0.44 0.70),e]
  linarith only [a,b]

theorem linear (hk : Continuous K) :
    (∫ t in (0:ℝ)..1, Local.line (-11) 14 t * sg (K t)) =
      -11 * Physical.L (fun t => sg (K t)) + 14 * Physical.R (fun t => sg (K t)) := by
  have hw : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id'
  have h : (fun t => Local.line (-11) 14 t * sg (K t)) =
      (fun t => -11*((1-t)*sg (K t)) + 14*(t*sg (K t))) := by
    ext t
    unfold Local.line
    ring
  rw [h,intervalIntegral.integral_add
    ((ShapeInt.integrable hk hw 0 1).const_mul (-11))
    ((ShapeInt.integrable hk continuous_id' 0 1).const_mul 14),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rfl

theorem right (hp : Continuous p) (hq : 0 < q)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, p t ≤ q) (hx : 0 ≤ u) (hy : 0.15*q ≤ v)
    (ha : 0.275 < Frame.left p u v) : 0.20 < Frame.right p u v := by
  have h (t : ℝ) (ht : t ∈ Icc (0.70:ℝ) 1) : 0 ≤ Physical.kernel p u v t := by
    have ht' : 0 ≤ t := by linarith [ht.1]
    apply le_trans _ (Tail.below hp hu u v t ⟨ht',ht.2⟩)
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) hx,mul_le_mul_of_nonneg_left hy ht',
      mul_nonneg (mul_nonneg hq.le ht') (sub_nonneg.mpr ht.1)]
  have c := (ShapeCore.cell hp u v).cont
  have e := weighted c h
  rw [linear c] at e
  unfold Frame.left at ha
  unfold Frame.right
  linarith only [ha,e]

theorem next (hp : Continuous p) (hq : 0 < q)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, p t ≤ q) (hx : 0.15*q ≤ u) (hy : -q/4 ≤ v) :
    -0.20 < Frame.left p u v := by
  have h := Tail.initial (ShapeCore.cell hp u v).cont
    (show (0.18:ℝ) ∈ Icc (0:ℝ) 1 from ⟨by norm_num,by norm_num⟩)
  have h' : 2*0.18-(0.18:ℝ)^2-1/2 ≤ Frame.left p u v := by
    apply h
    intro t ht
    have hw : t ≤ 1 := by linarith [ht.2]
    apply le_trans _ (Tail.below hp hu u v t ⟨ht.1,hw⟩)
    have a : 0 ≤ 0.15*(1-t)-t/4-t*(1-t)/2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 1.62-t by linarith [ht.2])]
    linarith only [mul_nonneg hq.le a,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hw),
      mul_le_mul_of_nonneg_left hy ht.1]
  linarith only [h']

variable {N m : ℕ} {P : Physical.Cells} {D : ℝ} {x z : Path}

theorem height (g : Stationary P N D x z) (law : Contacts.Lawful P N x)
    (hp : ∀ i < N, Continuous (P i)) (hpos : ∀ i < N, ∀ t ∈ Ioo (0:ℝ) 1, 0 < P i t)
    (hm : m < N) (hq : 0 < q)
    (hu : ∀ i, m ≤ i → i < N → ∀ t ∈ Ioo (0:ℝ) 1, P i t ≤ q)
    (hx : 0 ≤ x m) (hx' : x m ≤ q/4) (ha : 0.275 < A P x m) :
    x (m+1) < 0.15*q := by
  by_contra! hy
  have h₁ : 0 < x (m+1) := by linarith
  have hi : m+1 < N := lt_of_le_of_ne hm (fun e => h₁.ne' (g.ends.2 _ e.ge))
  have hb : 0.20 < B P x m := right (hp m hm) hq (hu m le_rfl hm) hx hy ha
  have e := Tail.maximum g law hp hpos hm hq hu (m+1+1) (by omega) hi
  rw [abs_of_nonneg hx,max_eq_right hx'] at e
  have hc : -0.20 < A P x (m+1) :=
    next (hp _ hi) hq (hu _ (by omega) hi) hy (by linarith only [(abs_le.mp e).1])
  have hg := g.balance (m+1) (by omega) hi
  rw [Nat.add_sub_cancel,Contacts.top g law (by omega) hi.le h₁.le] at hg
  linarith only [hb,hc,hg,(g.box m hm.le).2,(g.box _ hi).2]

#print axioms weighted
#print axioms linear
#print axioms right
#print axioms next
#print axioms height
end
end Periodic.TaperHeight
