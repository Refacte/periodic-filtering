import DirectContact
namespace Periodic.DirectInputs
noncomputable section
open Set Physical PoleLoss DirectRow DirectArcs DirectEdge PeakBridge PeakRecord
set_option maxHeartbeats 3500000

/-- These remaining moment and density inputs do not involve the
heights, arc lengths or sample depths. -/
structure Data (n : ℕ) (p : Cells) : Prop where
  start : Drop p (bank n) n 0
  knots : ∀ i < n, Drop p (bank n) (n-(i+1)) (2*i+2)
  sum : ∀ i < n, (∫ u in (0:ℝ)..1, p (2*i+2) u) ≤ 9*speed (n-(i+1))*R (p (2*i+2))
  window : ∀ i < n, ∀ u ∈ Icc (1-1/speed (n-(i+1))) 1,
    p (2*i+1) u ≤ 9*speed (n-(i+1))^2*R (p (2*i+2))
  endWindow : ∀ u ∈ Icc (1-0.018) 1, p (2*n+1) u ≤ 2.1
  endLow : ∀ u ∈ Ioo (0:ℝ) 1, 1.98 ≤ p (2*n+3) u

variable {p : Cells} {x d t e : Seq} {n : ℕ} (w : Row p x d t e)
  (hx : x 0 = 0) (hd : d 0 = 0) (a : Data n p)
include w hx hd a

theorem inputs : PeakRecord.Inputs n (fun i => X d t e (2*i)) (fun i => d (2*i)) := by
  refine ⟨⟨e 0,x 1/R (p 0),(w.arcs 0).term,(w.arcs 0).cap,?_,
    DirectEdge.cap w a.start,?_⟩,?_,?_⟩
  · have h₁ := (w.signs 0).resolve_left (not_lt.mpr hx.le)
    have h₂ := DirectRoot.entering (w.cont 0) (nonneg w _) (w.mono _) (termRoot w 0 h₁)
      (w.rootR 0 h₁.le)
    rw [le_div_iff₀ (mass w _)]
    rw [hx] at h₂
    linarith only [h₂.1,mul_pos h₁ ((w.term 0).mpr h₁)]
  · have ht := le_antisymm (le_of_not_gt (fun z => hx.not_gt ((w.init 0).mp z))) (w.arcs 0).init
    simp only [X,right,mul_zero,hd,ht]
    linarith only [sq_nonneg (e 0)]
  · intro i hi
    rw [show 2*(i+1)=2*i+2 by omega]
    exact DirectContact.site w (2*i) (a.knots i hi) (a.sum i hi) (a.window i hi)
  rw [show 2*(n+1)=2*n+2 by omega]
  exact DirectFinal.finalSite w (2*n) a.endWindow a.endLow

theorem active {D : ℝ} (hw : D ≤ RateTransfer.dy (-(4^(n+2)))) {i : ℕ} (hi : i ≤ n) :
    D < d (2*(i+1)) := PeakRecord.active (d:=fun j => d (2*j)) (i:=i) (inputs w hx hd a) hw hi

#print axioms inputs
#print axioms active
end
end Periodic.DirectInputs
