import DirectArcs
namespace Periodic.DirectFinal
noncomputable section
open Set Physical PoleLoss DirectRow DirectArcs
set_option maxHeartbeats 3000000

variable {p : Cells} {x d t e : Seq} (w : Row p x d t e) (i : ℕ)
include w

theorem negative {Q v : ℝ} (hq : 0 ≤ Q)
    (window : ∀ u ∈ Icc (1-v) 1, p i u ≤ Q) (hn : x (i+1) < 0) :
    0 < x (i+2) ∧ e i = 0 ∧ 0 < 1-t i ∧
    (1-t i ≤ v → (1-t i)*(R (p i)-(1-t i)*Q)+t i*(-x (i+1)) ≤ (1-t i)*x i) := by
  have ht := (w.signs i).resolve_right (not_lt.mpr hn.le)
  have a := initRoot w i ht
  refine ⟨(w.signs (i+1)).resolve_left (not_lt.mpr hn.le),
    le_antisymm (le_of_not_gt (fun g => hn.not_gt ((w.term i).mp g))) (w.arcs i).term,
    sub_pos.mpr a.2,?_⟩
  intro hv
  apply DirectRoot.preceding (w.cont i) (nonneg w i) (Ioo_subset_Icc_self a)
    (w.rootL i ht.le) hq
  intro u hu
  exact window u ⟨by linarith only [hu.1,hv],hu.2⟩

theorem bound {Q v : ℝ} (hv : 0 ≤ v)
    (window : ∀ u ∈ Icc (1-v) 1, p i u ≤ Q) :
    p (i+1) 0 ≤ Q ∧ x i ≤ R (p i)+Q/2+2*x (i+1)-x (i+2) := by
  have hq : p (i+1) 0 ≤ Q := (w.join i).symm.trans_le
    (window 1 ⟨sub_le_self _ hv,le_rfl⟩)
  exact ⟨hq,by linarith only [w.tap i,hatL w (i+1) hq]⟩

theorem finalSite (window : ∀ u ∈ Icc (1-0.018) 1, p (i+1) u ≤ 2.1)
    (low : ∀ u ∈ Ioo (0:ℝ) 1, 1.98 ≤ p (i+3) u) :
    PeakRecord.Final (X d t e i) (d (i+2)) := by
  obtain ⟨hq,hx⟩ := bound w (i+1) (by norm_num : (0:ℝ) ≤ 0.018) window
  refine ⟨t (i+1),e (i+1),t (i+2),e (i+2),t (i+3),e (i+3),
    x (i+1),x (i+2),x (i+3),R (p (i+1)),block w i,w.arcs _,
    (following w (i+2)).energy,bend w (i+3) low,hx,?_,?_⟩
  · intro h
    exact (negative w (i+1) (by norm_num) window h).2
  intro h
  apply DirectRoot.last (w.cont (i+2)) (termRoot w (i+2) h) (w.rootR (i+2) h.le)
  intro u hu
  exact (w.mono (i+2) (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hu) hu.1.le).trans hq

#print axioms negative
#print axioms bound
#print axioms finalSite
end
end Periodic.DirectFinal
