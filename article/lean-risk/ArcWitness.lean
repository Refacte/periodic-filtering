import ArcPrice
import ShapeCore

namespace Periodic.ArcWitness
noncomputable section
open Set ClipChord ArcCost Physical Frame
set_option maxHeartbeats 2000000

/-- Two contacts with nonpositive kernel, with either endpoint allowed
to stay strictly negative even at the cell boundary. -/
structure Test (K : ℝ → ℝ) (g : ℝ) : Prop where
  pos : 0 < g
  anchors : ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ g ≤ b-a ∧ K a ≤ 0 ∧ K b ≤ 0

theorem arc {K : ℝ → ℝ} {g : ℝ} (c : Continuous K) (h : Test K g) :
    ∃ l r, Arc K l r ∧ g ≤ r-l := by
  obtain ⟨a,b,ha,hb,hg,u,v⟩ := h.anchors
  have ab : a < b := sub_pos.mp (h.pos.trans_le hg)
  have m : ∃ l ∈ Icc 0 a, K l ≤ 0 ∧ (0 < l → K l = 0) := by
    rcases le_total (K 0) 0 with j|j
    · exact ⟨0,⟨le_rfl,ha⟩,j,fun p => (lt_irrefl _ p).elim⟩
    obtain ⟨l,hl,e⟩ := intermediate_value_Icc' ha c.continuousOn (show (0:ℝ) ∈ Icc (K a) (K 0) from ⟨u,j⟩)
    exact ⟨l,hl,e.le,fun _ => e⟩
  have n : ∃ r ∈ Icc b 1, K r ≤ 0 ∧ (r < 1 → K r = 0) := by
    rcases le_total (K 1) 0 with j|j
    · exact ⟨1,⟨hb,le_rfl⟩,j,fun p => (lt_irrefl _ p).elim⟩
    obtain ⟨r,hr,e⟩ := intermediate_value_Icc hb c.continuousOn (show (0:ℝ) ∈ Icc (K b) (K 1) from ⟨v,j⟩)
    exact ⟨r,hr,e.le,fun _ => e⟩
  obtain ⟨l,hl,k,p⟩ := m
  obtain ⟨r,hr,w,q⟩ := n
  exact ⟨l,r,⟨hl.1,hr.2,(hl.2.trans_lt ab).trans_le hr.1,k,w,p,q⟩,
    hg.trans (sub_le_sub hr.1 hl.2)⟩

theorem upper {p : ℝ → ℝ} {x y X Y g : ℝ}
    (hx : x ≤ X) (hy : y ≤ Y) (h : Test (kernel p X Y) g) :
    Test (kernel p x y) g := by
  have le (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : kernel p x y t ≤ kernel p X Y t := by
    unfold kernel
    linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_right hy ht.1]
  obtain ⟨a,b,ha,hb,hg,u,v⟩ := h.anchors
  have ab := (sub_pos.mp (h.pos.trans_le hg)).le
  exact ⟨h.pos,a,b,ha,hb,hg,(le a ⟨ha,ab.trans hb⟩).trans u,
    (le b ⟨ha.trans ab,hb⟩).trans v⟩

/-- The physical price comparison. The two trial cells share one height,
and the reference only needs continuity of its two kernels. -/
theorem price {p q : ℝ → ℝ} (cp : Continuous p) (cq : Continuous q)
    {P Q g h x y z X Y Z : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (bp : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ p t) (bq : ∀ t ∈ Ioo (0:ℝ) 1, Q ≤ q t)
    (a : Test (kernel p x y) g) (b : Test (kernel q y z) h) :
    ((right p x y+left q y z)/2 - (right p X Y+left q Y Z)/2)^2 ≤
      16*(1/(P*g)+1/(Q*h))*(energy (kernel p x y) (kernel p X Y)+
        energy (kernel q y z) (kernel q Y Z)) := by
  obtain ⟨l,r,u,v⟩ := arc (ShapeCore.cell cp x y).cont a
  obtain ⟨i,j,m,n⟩ := arc (ShapeCore.cell cq y z).cont b
  exact ArcPrice.incident (ShapeCore.cell cp x y) hp bp u a.pos v (ShapeCore.cell cp X Y).cont
    (ShapeCore.cell cq y z) hq bq m b.pos n (ShapeCore.cell cq Y Z).cont

#print axioms arc
#print axioms upper
#print axioms price
end
end Periodic.ArcWitness
