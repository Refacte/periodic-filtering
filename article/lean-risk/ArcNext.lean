import ArcCentral

namespace Periodic.ArcNext
noncomputable section
open Set ArcSecant ArcSigns ArcBridge
set_option maxHeartbeats 2500000

variable {p K D : ℝ → ℝ} {ℓ x y z t e a b : ℝ}

theorem extrapolate (h : Local.Cell K D p) (hp : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ p u)
    (ht : 0 ≤ t) (he : 0 ≤ e) (gap : t < 1-e)
    (kt : K t=0) (ke : K (1-e) ≤ 0) : 0 ≤ K 0 := by
  rcases ht.eq_or_lt with v|v
  · subst t;exact kt.ge
  have h₁ := (Curvature.support h hp ht (sub_le_self _ he) gap).1
  have hs : D t ≤ 0 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr gap)
    linarith only [h₁,kt,ke]
  linarith only [kt,mul_nonpos_of_nonpos_of_nonneg hs ht,
    (Curvature.support h hp le_rfl (gap.le.trans (sub_le_self _ he)) v).2]

theorem lower (hc : Continuous p)
    (hp : ∀ u ∈ Ioo (0:ℝ) 1, 1-ℓ*(1+u) ≤ p u)
    (hl : 0 ≤ ℓ) (ar : Arcs p y z a b) (hy : 0 ≤ y) :
    a*(1-b)*(3-5*ℓ) ≤ 3*y := by
  have g := subtract (ShapeCore.cell hc (y/2) (z/2)) 1 ℓ (-1) a (1-b)
  have m := extrapolate g (by
    intro u hu
    linarith only [hp u hu]) ar.tl ar.el ar.gap (by
    rw [ar.hitL hy]
    unfold model ArcCubic.curve
    ring) (by
    unfold model ArcCubic.curve
    linarith only [ar.valR])
  rw [(Physical.values _ _ _).1] at m
  unfold model ArcCubic.curve at m
  have h : 0 ≤ 1-a+b := by linarith only [ar.gap,ar.el]
  linarith only [m,mul_nonneg (mul_nonneg ar.tl (ar.tl.trans ar.gap.le)) (mul_nonneg h hl)]

/-- The second entry inequality, valid for either sign of z. -/
theorem comparison (hc : Continuous p) (c : ConvexOn ℝ (Ici 0) p)
    (hn : p 0=1) (hd : 1-p 1=ℓ) (hl : 0 ≤ ℓ)
    (left : Arcs (Physical.cells p 0) x y t e)
    (right : Arcs (Physical.cells p 1) y z a b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a*(1-b)*(3-5*ℓ) ≤ e*(1-t)*(3-ℓ*(2+t-e)) := by
  have h (i : ℕ) : Continuous (Physical.cells p i) := by unfold Physical.cells;fun_prop
  have k := lower (h 1) (by
    intro u hu
    have g := after c 0 u hu
    simp only [knots,zero_add,Nat.cast_zero,Nat.cast_one,hn] at g
    linarith only [g,hd,congrArg (fun v => v*u) hd]) hl right hy
  have j := ArcCubic.right (ShapeCore.cell (h 0) (x/2) (y/2)) (before c 0)
    left.tl (sub_le_self _ left.el) left.gap (left.hitL hx) (left.hitR hy)
  rw [(Physical.values _ _ _).2] at j
  simp only [knots,zero_add,Nat.cast_zero,Nat.cast_one,hn] at j
  linarith only [j,k,congrArg (fun v => v*e*(1-t)*(2+t-e)) hd]

#print axioms extrapolate
#print axioms lower
#print axioms comparison
end
end Periodic.ArcNext
