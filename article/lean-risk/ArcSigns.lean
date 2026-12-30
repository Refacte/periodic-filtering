import Shape

namespace Periodic.ArcSigns
noncomputable section
open Set Physical Frame ShapeInt
set_option maxHeartbeats 2000000

variable {p : ℝ → ℝ} {x y t e : ℝ}

structure Arcs (p : ℝ → ℝ) (x y t e : ℝ) : Prop where
  tl : 0 ≤ t
  el : 0 ≤ e
  gap : t < 1-e
  tlive : 0 < t ↔ 0 < x
  elive : 0 < e ↔ 0 < y
  hitL : 0 ≤ x → kernel p (x/2) (y/2) t = 0
  hitR : 0 ≤ y → kernel p (x/2) (y/2) (1-e) = 0
  valL : kernel p (x/2) (y/2) t ≤ 0
  valR : kernel p (x/2) (y/2) (1-e) ≤ 0

theorem arcs (hp : Continuous p) (hn : ∃ u ∈ Ioo (0:ℝ) 1, kernel p (x/2) (y/2) u < 0) :
    ∃ t e, Arcs p x y t e := by
  let K := kernel p (x/2) (y/2)
  obtain ⟨u,hu,he⟩ := hn
  have hc := (ShapeCore.cell hp (x/2) (y/2)).cont.continuousOn
    (s:=Icc (0:ℝ) u)
  have k₀ : K 0 = x/2 := (values _ _ _).1
  have k₁ : K 1 = y/2 := (values _ _ _).2
  have hl : ∃ t, 0 ≤ t ∧ t < u ∧ (0 < t ↔ 0 < x) ∧ (0 ≤ x → K t = 0) ∧ K t ≤ 0 := by
    rcases lt_or_ge 0 x with hx|hx
    · obtain ⟨t,ht,et⟩ := intermediate_value_Ioo' hu.1.le hc
        (show (0:ℝ) ∈ Ioo (K u) (K 0) from ⟨he,by linarith only [k₀,hx]⟩)
      exact ⟨t,ht.1.le,ht.2,iff_of_true ht.1 hx,fun _ => et,et.le⟩
    exact ⟨0,le_rfl,hu.1,iff_of_false (lt_irrefl _) hx.not_gt,
      fun hm => by linarith only [hm,hx,k₀],by linarith only [hx,k₀]⟩
  obtain ⟨a,ha,ua,sa,ka,va⟩ := hl
  rcases lt_or_ge 0 y with hy|hy
  · obtain ⟨b,hb,eb⟩ := intermediate_value_Ioo hu.2.le
      (ShapeCore.cell hp (x/2) (y/2)).cont.continuousOn
      (show (0:ℝ) ∈ Ioo (K u) (K 1) from ⟨he,by linarith only [k₁,hy]⟩)
    refine ⟨a,1-b,ha,sub_nonneg.mpr hb.2.le,by linarith only [ua,hb.1],sa,
      iff_of_true (sub_pos.mpr hb.2) hy,ka,?_,va,?_⟩
    · intro _
      rw [sub_sub_cancel]
      exact eb
    · rw [sub_sub_cancel]
      exact eb.le
  refine ⟨a,0,ha,le_rfl,by linarith only [ua,hu.2],sa,iff_of_false (lt_irrefl _) hy.not_gt,
    ka,?_,va,?_⟩
  · intro hm
    rw [sub_zero]
    change K 1 = 0
    linarith only [hm,hy,k₁]
  · rw [sub_zero]
    change K 1 ≤ 0
    linarith only [hy,k₁]

theorem moments (hp : Continuous p) (hq : ∀ u ∈ Ioo (0:ℝ) 1, 0 < p u)
    (a : Arcs p x y t e) :
    Frame.left p (x/2) (y/2) = -1/2+2*t-t^2+e^2 ∧
    Frame.right p (x/2) (y/2) = -1/2+t^2+2*e-e^2 := by
  let K := kernel p (x/2) (y/2)
  have g := ShapeCore.cell hp (x/2) (y/2)
  have hr : 1-e ≤ 1 := sub_le_self _ a.el
  have l (u : ℝ) (hu : u ∈ Ioo 0 t) : sg (K u) = 1 := by
    apply if_neg
    intro m
    exact (a.hitL (a.tlive.mp (hu.1.trans hu.2)).le).not_lt
      (ShapeGeo.middle g hq hu.1.le hr m.le a.valR t ⟨hu.2,a.gap⟩)
  have m (u : ℝ) (hu : u ∈ Ioo t (1-e)) : sg (K u) = -1 :=
    if_pos (ShapeGeo.middle g hq a.tl hr a.valL a.valR u hu)
  have f (u : ℝ) (hu : u ∈ Ioo (1-e) 1) : sg (K u) = 1 := by
    apply if_neg
    intro w
    exact (a.hitR (a.elive.mp (by linarith only [hu.1,hu.2])).le).not_lt
      (ShapeGeo.middle g hq a.tl hu.2.le a.valL w.le (1-e) ⟨a.gap,hu.1⟩)
  have sum (r s : ℝ) :
      (∫ u in (0:ℝ)..1, Local.line r s u * sg (K u)) =
      r + (s-r)/2 - 2*((1-e-t)*r+((1-e)^2-t^2)/2*(s-r)) := by
    have hi := ShapeInt.integrable g.cont (Local.line_cont r s)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1-e)) (hi (1-e) 1),
       ← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (1-e)),
       ShapeInt.constant a.tl 1 l,ShapeInt.constant a.gap.le (-1) m,ShapeInt.constant hr 1 f]
    ring
  have u := sum 1 0
  have v := sum 0 1
  rw [one] at u
  rw [two] at v
  exact ⟨u.trans (by ring),v.trans (by ring)⟩

#print axioms arcs
#print axioms moments
end
end Periodic.ArcSigns
