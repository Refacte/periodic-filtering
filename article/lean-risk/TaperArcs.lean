import TaperEnd

namespace Periodic.TaperArcs
noncomputable section
open Physical Frame ShapeInt Set
set_option maxHeartbeats 2200000
variable {p : ℝ → ℝ} {x y t r : ℝ}

theorem roots (hp : Continuous p) (hx : 0 < x) (hy : 0 ≤ y) (ha : Frame.left p x y < 1/2) :
    ∃ t r : ℝ, 0 < t ∧ t < r ∧ r ≤ 1 ∧ kernel p x y t = 0 ∧ kernel p x y r = 0 := by
  let K := kernel p x y
  have h := ShapeCore.cell hp x y
  have hn : ∃ w ∈ Ioo (0:ℝ) 1, K w < 0 := by
    by_contra! he
    have e := ShapeInt.constant (K:=K) zero_le_one 1
      (fun w hw => if_neg (not_lt.mpr (he w hw))) 1 0
    rw [ShapeInt.one] at e
    change (∫ u in (0:ℝ)..1, (1-u)*sg (K u)) < 1/2 at ha
    linarith only [e,ha]
  obtain ⟨w,hw,he⟩ := hn
  obtain ⟨t,ht,et⟩ := intermediate_value_Ioo' hw.1.le h.cont.continuousOn
    (show (0:ℝ) ∈ Ioo (K w) (K 0) from ⟨he,hx.trans_eq (values p x y).1.symm⟩)
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc hw.2.le h.cont.continuousOn
    (show (0:ℝ) ∈ Icc (K w) (K 1) from ⟨he.le,hy.trans_eq (values p x y).2.symm⟩)
  exact ⟨t,r,ht.1,ht.2.trans_le hr.1,hr.2,et,er⟩

theorem arcs (hp : Continuous p) (hq : ∀ u ∈ Ioo (0:ℝ) 1, 0 < p u)
    (ht : 0 < t) (hr : r ≤ 1) (htr : t < r)
    (et : kernel p x y t = 0) (er : kernel p x y r = 0) :
    Frame.left p x y = -1/2 + 2*t-t^2+(1-r)^2 ∧ Frame.right p x y = 1/2+t^2-r^2 := by
  let K := kernel p x y
  have h := ShapeCore.cell hp x y
  have i (u : ℝ) (hu : u ∈ Ioo 0 t) : sg (K u) = 1 := by
    apply if_neg
    intro e
    exact et.not_lt (ShapeGeo.middle h hq hu.1.le hr e.le er.le t ⟨hu.2,htr⟩)
  have m (u : ℝ) (hu : u ∈ Ioo t r) : sg (K u) = -1 :=
    if_pos (ShapeGeo.middle h hq ht.le hr et.le er.le u hu)
  have f (u : ℝ) (hu : u ∈ Ioo r 1) : sg (K u) = 1 := by
    apply if_neg
    intro e
    exact er.not_lt (ShapeGeo.middle h hq ht.le hu.2.le et.le e.le r ⟨htr,hu.1⟩)
  have sum (a b : ℝ) :
      (∫ u in (0:ℝ)..1, Local.line a b u * sg (K u)) =
      a + (b-a)/2 - 2*((r-t)*a+(r^2-t^2)/2*(b-a)) := by
    have hi := ShapeInt.integrable h.cont (Local.line_cont a b)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r 1),
       ← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t r),
       ShapeInt.constant ht.le 1 i,ShapeInt.constant htr.le (-1) m,ShapeInt.constant hr 1 f]
    ring
  have a := sum 1 0
  have b := sum 0 1
  rw [one] at a
  rw [two] at b
  exact ⟨a.trans (by ring),b.trans (by ring)⟩

theorem final_height (hp : Continuous p) {q : ℝ}
    (hu : ∀ u ∈ Ioo (0:ℝ) 1, 0.69*q ≤ p u)
    (ht : 0 < t) (hr : r ≤ 1) (htr : t < r)
    (et : kernel p x y t = 0) (er : kernel p x y r = 0) :
    0.69*q*(1-t)*(1-r)/2 ≤ y := by
  obtain ⟨w,hw,e⟩ := Local.divided (ShapeCore.cell hp x y) ht.le hr htr et er 1
    ⟨zero_le_one,le_rfl⟩
  rw [(values p x y).2] at e
  linarith only [e,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hu w hw) (sub_nonneg.mpr (htr.le.trans hr))) (sub_nonneg.mpr hr)]

#print axioms roots
#print axioms arcs
#print axioms final_height
end
end Periodic.TaperArcs
