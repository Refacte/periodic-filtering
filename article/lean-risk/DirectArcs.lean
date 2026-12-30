import DirectRow
namespace Periodic.DirectArcs
noncomputable section
open Set Physical PoleLoss DirectRow
set_option maxHeartbeats 3000000

def X (d t e : Seq) (i : ℕ) := right (t i) (e i)+d i
variable {p : Cells} {x d t e : Seq} (w : Row p x d t e) (i : ℕ)
include w

theorem block : Block (t (i+1)) (e (i+1)) (t (i+2)) (e (i+2))
    (X d t e i+d (i+2)) (d (i+2)) := by
  refine ⟨w.arcs _,w.arcs _,(w.depth _).1,(w.depth _).2,?_,?_,?_⟩
  · unfold X
    linarith only [(intervals (w.arcs i)).2.2.1,(w.depth i).1]
  · unfold X
    linarith only [w.bal i,(w.depth (i+1)).1]
  linarith only [w.bal (i+1),(w.depth (i+1)).1,(w.depth (i+3)).1]

theorem compare (h₁ : 0 < t i) (h₂ : 0 < e i) (h₃ : 0 ≤ x (i+2)) :
    e i * (1-t i) ≤ t (i+1)*(1-e (i+1)) := by
  have a (k : ℕ) (hl : 0 ≤ x k) (hr : 0 ≤ x (k+1)) :=
    ArcQuadratic.two (x:=2*x k) (y:=2*x (k+1)) (q:=p k 1) (Q:=p k 0)
      (w.cont k) (fun u hu =>
        ⟨w.mono k (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr zero_le_one) hu.2.le,
        w.mono k (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hu) hu.1.le⟩)
      (w.arcs k).init (w.arcs k).term (w.sep k)
      (by simpa using w.rootL k hl) (by simpa using w.rootR k hr)
  have h := ((w.term i).mp h₂).le
  have l := (a i ((w.init i).mp h₁).le h).2.1
  have r := (a (i+1) h h₃).1.2
  apply (mul_le_mul_iff_right₀ (w.pos i 1 (right_mem_Icc.mpr zero_le_one))).mp
  rw [← w.join i] at r
  linarith only [l,r]

theorem following : PeakArcs.Next (X d t e i) (t (i+1)) (e (i+1)) := by
  refine ⟨w.arcs _,?_,t (i+2),e (i+2),e (i+3),x (i+3),w.arcs _,
    (w.arcs _).term,(w.arcs _).cap,?_,?_,compare w (i+1)⟩
  · unfold X
    linarith only [w.bal i,(w.depth (i+1)).1,(w.depth (i+2)).2]
  · intro h
    have z := w.zero _ ((w.term (i+1)).mp h)
    linarith only [w.bal (i+1),z,(w.depth (i+1)).1,(w.depth (i+3)).1]
  intro h hn
  have z := w.zero _ ((w.term (i+1)).mp h)
  have z' := w.zero _ ((w.signs (i+3)).resolve_left (not_lt.mpr hn.le))
  have a := le_antisymm (le_of_not_gt (fun g => hn.not_gt ((w.term (i+2)).mp g)))
    (w.arcs (i+2)).term
  have b := le_antisymm (le_of_not_gt (fun g => hn.not_gt ((w.init (i+3)).mp g)))
    (w.arcs (i+3)).init
  have j := w.bal (i+2)
  unfold left right at j
  rw [a,b,z,z'] at j
  linarith only [j,(w.depth (i+3)).1]

#print axioms block
#print axioms compare
#print axioms following
end
end Periodic.DirectArcs
