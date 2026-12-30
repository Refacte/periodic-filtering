import CenterSigns
import CenterBound
import ArcWitness
namespace Periodic.CenterPrice
noncomputable section
open Set MeasureTheory ArcCost ClipChord Physical ArcWitness Frame
set_option maxHeartbeats 2300000
variable {K D W J E U : ℝ → ℝ} {P l r a b u : ℝ}

theorem directed (c : Local.Cell K D W) (d : Local.Cell J E U)
    (hp : 0 < P) (p : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t)
    (q : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ U t)
    (s : CenterFloor.Support K l r) (h : CenterFloor.Support J a b) :
    P*CenterForm.lower (r-l) (b-a) (a+b-(l+r)) ≤ 2*∫ t in mismatch K J, |K t| := by
  have v := CenterSigns.matchSet c d hp p q s h
  obtain ⟨i,j,k⟩ := CenterFloor.order h
  rw [setIntegral_congr_set v]
  exact CenterBound.directed c hp.le p s i j k

theorem single (c : Local.Cell K D W) (d : Local.Cell J E U)
    (hp : 0 < P) (p : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t)
    (q : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ U t)
    (s : CenterFloor.Support K l r) (hu : u^3 = 2) :
    (u-1)/2*P*(r-l)*(volume.real (mismatch K J))^2 ≤ 2*∫ t in mismatch K J, |K t| := by
  obtain ⟨a,b,h⟩ := CenterSigns.existsSupport d.cont
  have v := CenterSigns.matchSet c d hp p q s h
  obtain ⟨i,j,k⟩ := CenterFloor.order h
  rw [setIntegral_congr_set v,measureReal_congr v]
  exact CenterBound.single c hp.le p s i j k hu

theorem both (c : Local.Cell K D W) (d : Local.Cell J E U)
    (hp : 0 < P) (p : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t)
    (q : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ U t)
    (s : CenterFloor.Support K l r) (h : CenterFloor.Support J a b) :
    P*((r-l)+(b-a))*(volume.real (mismatch K J))^2/4 ≤ energy K J := by
  have v := CenterSigns.matchSet c d hp p q s h
  rw [ArcCost.formula c.cont d.cont, integral_const_mul,setIntegral_congr_set v,measureReal_congr v]
  exact CenterBound.both c d hp.le p q s h

theorem cell (c : Local.Cell K D W) (d : Local.Cell J E U)
    (hp : 0 < P) (p : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t)
    (q : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ U t)
    (s : Arc K l r) {g : ℝ} (w : g ≤ r-l) :
    P*g*(volume.real (mismatch K J))^2 ≤ 4*energy K J := by
  obtain ⟨a,b,h⟩ := CenterSigns.existsSupport d.cont
  have f := both c d hp p q (Or.inl s) h
  have e : g ≤ (r-l)+(b-a) := le_add_of_le_of_nonneg w (sub_nonneg.mpr (CenterFloor.order h).2.1)
  linarith only [f,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e hp.le)
    (sq_nonneg (volume.real (mismatch K J)))]

/-- The incident estimate with coefficient two on actual cell kernels. -/
theorem price {p q : ℝ → ℝ} (cp : Continuous p) (cq : Continuous q)
    {P Q g h x y z X Y Z : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (bp : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ p t) (bq : ∀ t ∈ Ioo (0:ℝ) 1, Q ≤ q t)
    (a : Test (kernel p x y) g) (b : Test (kernel q y z) h) :
    ((right p x y+left q y z)/2 - (right p X Y+left q Y Z)/2)^2 ≤
      4*(1/(P*g)+1/(Q*h))*(energy (kernel p x y) (kernel p X Y)+
        energy (kernel q y z) (kernel q Y Z)) := by
  obtain ⟨l,r,u,v⟩ := arc (ShapeCore.cell cp x y).cont a
  obtain ⟨i,j,m,n⟩ := arc (ShapeCore.cell cq y z).cont b
  have e1 := CenterPrice.cell (ShapeCore.cell cp x y) (ShapeCore.cell cp X Y) hp bp bp u v
  have e2 := CenterPrice.cell (ShapeCore.cell cq y z) (ShapeCore.cell cq Y Z) hq bq bq m n
  have f := ArcPrice.variation (ShapeCore.cell cp x y).cont (ShapeCore.cell cp X Y).cont
    (ShapeCore.cell cq y z).cont (ShapeCore.cell cq Y Z).cont
  change (ArcPrice.total (kernel p x y) (kernel q y z) -
    ArcPrice.total (kernel p X Y) (kernel q Y Z))^2 ≤ _
  rw [← sq_abs]
  apply le_trans (pow_le_pow_left₀ (abs_nonneg _) f 2)
  have k := SoftArc.incident (a:=volume.real (mismatch (kernel p x y) (kernel p X Y)))
    (b:=volume.real (mismatch (kernel q y z) (kernel q Y Z)))
    (E:=(energy (kernel p x y) (kernel p X Y)+energy (kernel q y z) (kernel q Y Z))/4)
    (mul_pos hp a.pos) (mul_pos hq b.pos) (by linarith only [e1,e2])
  linarith only [k]

#print axioms directed
#print axioms single
#print axioms both
#print axioms cell
#print axioms price
end
end Periodic.CenterPrice
