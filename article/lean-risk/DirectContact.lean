import DirectFinal
import DirectEdge
import DirectDepth
import Mathlib.Tactic.FieldSimp
namespace Periodic.DirectContact
noncomputable section
open Set Physical PoleLoss DirectRow DirectArcs DirectEdge PeakBridge
set_option maxHeartbeats 3700000

variable {p : Cells} {x d t e : Seq} {m N : ℕ} {g : Grid N}
    (w : Row p x d t e) (i : ℕ)
include w

theorem site (a : Drop p g m (i+2))
    (massBound : (∫ u in (0:ℝ)..1, p (i+2) u) ≤ 9*speed m*R (p (i+2)))
    (window : ∀ u ∈ Icc (1-1/speed m) 1, p (i+1) u ≤ 9*speed m^2*R (p (i+2))) :
    PeakLocal.Contact g m (X d t e i) (X d t e (i+2)) (d (i+2)) := by
  have hg := mass w (i+2)
  have hp := (PeakBridge.scale m).1
  have hq := DirectFinal.bound w (i+1) (by positivity : 0 ≤ 1/speed m) window
  refine ⟨t (i+1),e (i+1),t (i+2),e (i+2),t (i+3),e (i+3),
    x (i+2)/R (p (i+2)),x (i+3)/R (p (i+2)),9*speed m^2,
    block w i,rfl,following w (i+2),?_,DirectEdge.cap w a,floorBound w a,
    by positivity,le_rfl,?_,?_,?_⟩
  · rw [(ratios w a).1]
    exact DirectDepth.estimate w i
  · intro y₁ x₁
    have xp := (div_pos_iff_of_pos_right hg).mp x₁
    have yp := (div_pos_iff_of_pos_right hg).mp y₁
    have h := DirectRoot.starting (w.cont (i+2)) (nonneg w _)
      (Ioo_subset_Icc_self (initRoot w (i+2) xp)) yp.le (w.rootL _ xp.le)
    rw [← mul_div_assoc,div_le_iff₀ hg]
    linarith only [h,mul_le_mul_of_nonneg_left massBound (w.arcs (i+2)).init]
  · intro y₁
    have yp := (div_pos_iff_of_pos_right hg).mp y₁
    have h := DirectRoot.entering (w.cont (i+2)) (nonneg w _) (w.mono _)
      (termRoot w (i+2) yp) (w.rootR _ yp.le)
    constructor <;> field_simp <;> linarith only [h.1,h.2]
  intro xn
  have hl : x (i+2) < 0 := lt_of_not_ge (fun ht => xn.not_ge (div_nonneg ht hg.le))
  obtain ⟨yp,he,ht,hr⟩ := DirectFinal.negative w (i+1) (by positivity) window hl
  refine ⟨div_pos yp hg,he,ht,x (i+1)/R (p (i+2)),R (p (i+1))/R (p (i+2)),?_,?_⟩
  · field_simp
    linarith only [hq.2]
  intro ht'
  field_simp
  linarith only [hr ht']

#print axioms site
end
end Periodic.DirectContact
