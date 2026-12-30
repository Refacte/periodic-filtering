import SignPrice
import ShapeGeo

namespace Periodic.FourCells
noncomputable section
open Frame Set Physical
set_option maxHeartbeats 1800000
variable {p : ℝ → ℝ} {q u v : ℝ}

theorem first (hp : Continuous p) (hpos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t)
    (h : kernel p 0 u (1-1/10000000) < 0) :
    Frame.right p 0 u ≤ -0.4999998 := by
  have g := ShapeCore.cell hp 0 u
  have he := ShapeGeo.middle g hpos le_rfl (by norm_num : (1-1/10000000:ℝ) ≤ 1)
    (values p 0 u).1.le h.le
  have hv : Frame.right p 0 u ≤ 1/2-(1-1/10000000:ℝ)^2 :=
    SignPrice.start g.cont (by norm_num) (by norm_num) he
  linarith

theorem second (hp : Continuous p) (hpos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t)
    (hq : 0 < q) (hu : u ≤ 2*q) (ha : 0.4999992 ≤ Frame.left p u v) :
    -0.003*q ≤ v ∧ 0.498 ≤ Frame.right p u v := by
  have g := ShapeCore.cell hp u v
  constructor
  · by_contra! hy
    have hs (t : ℝ) (ht : t ∈ Ioo (0.999:ℝ) 1) : kernel p u v t < 0 := by
      apply lt_of_le_of_lt (Tail.above hp hpos u v t ⟨by linarith [ht.1],ht.2.le⟩)
      linarith only [hq,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2.le),
        mul_le_mul_of_nonneg_left hy.le (show 0 ≤ t by linarith [ht.1]),
        mul_le_mul_of_nonneg_right ht.1.le hq.le]
    have hv := SignPrice.negative g.cont (by norm_num) (by norm_num) le_rfl hs
    unfold Frame.left at ha
    linarith
  · have h := (abs_le.mp (SignPrice.transfer g.cont (by norm_num : (0:ℝ) ≤ 0.999)
      (by norm_num))).1
    unfold Frame.left at ha
    unfold Frame.right
    linarith only [ha,h]

theorem third (hp : Continuous p) (hcap : ∀ t ∈ Ioo (0:ℝ) 1, p t ≤ q)
    (hq : 0 < q) (hu : -0.003*q ≤ u) (ha : Frame.left p u v ≤ -0.4979) :
    v ≤ 0.026*q ∧ Frame.right p u v ≤ -0.40 := by
  have g := ShapeCore.cell hp u v
  constructor
  · by_contra! hy
    have hs (t : ℝ) (ht : t ∈ Ioo (0.95:ℝ) 1) : 0 ≤ kernel p u v t := by
      have ht' : 0 ≤ t := by linarith [ht.1]
      apply le_trans _ (Tail.below hp hcap u v t ⟨ht',ht.2.le⟩)
      have ht'' : 0 ≤ -0.003*(1-t)+0.026*t - t*(1-t)/2 := by
        nlinarith only [ht.1,sq_nonneg (t-0.95)]
      linarith only [mul_nonneg hq.le ht'',mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2.le),
        mul_le_mul_of_nonneg_left hy.le ht']
    have hv := SignPrice.positive g.cont (by norm_num) (by norm_num) hs
    unfold Frame.left at ha
    linarith
  · have h := (abs_le.mp (SignPrice.transfer g.cont (by norm_num : (0:ℝ) ≤ 0.95)
      (by norm_num))).2
    unfold Frame.left at ha
    unfold Frame.right
    linarith only [ha,h]

theorem fourth (hp : Continuous p) (hl : ∀ t ∈ Ioo (0:ℝ) 1, 0.96*q ≤ p t)
    (hq : 0 < q) (hu : u ≤ 0.026*q) (hv : v ≤ q/4) :
    Frame.left p u v ≤ 0.326 := by
  have hs (t : ℝ) (ht : t ∈ Ioo (0.15:ℝ) 0.26) : kernel p u v t < 0 := by
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    obtain ⟨c,hc,e⟩ := Tail.repr hp u v t ht'
    have h : (1-t)*0.026 + t/4 - 0.96*t*(1-t)/2 < 0 := by
      linarith only [ht.1,mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)]
    linarith only [e,mul_neg_of_pos_of_neg hq h,
      mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht'.2),mul_le_mul_of_nonneg_left hv ht'.1,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hl c hc) ht'.1)
        (sub_nonneg.mpr ht'.2)]
  have h := SignPrice.negative (ShapeCore.cell hp u v).cont (by norm_num)
    (by norm_num) (by norm_num) hs
  unfold Frame.left
  linarith

#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
end
end Periodic.FourCells

