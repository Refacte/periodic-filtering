import DirectArcs
namespace Periodic.DirectDepth
noncomputable section
open Set Physical PoleLoss DirectRow
set_option maxHeartbeats 3000000
variable {p : Cells} {x d t e : Seq} (w : Row p x d t e) (i : ℕ)
include w

theorem arc (h : d (i+2) > 0) : d (i+2) ≤ e (i+2)^4 := by
  have hn := le_of_not_gt (fun g => h.ne' (w.zero _ g))
  have hl := (w.signs (i+1)).resolve_right (not_lt.mpr hn)
  have hr := (w.signs (i+2)).resolve_left (not_lt.mpr hn)
  have zl := w.zero (i+1) hl
  have zr := w.zero (i+3) hr
  have z := le_antisymm (le_of_not_gt (fun g => hn.not_gt ((w.term (i+1)).mp g)))
    (w.arcs (i+1)).term
  have a := le_antisymm (le_of_not_gt (fun g => hn.not_gt ((w.init (i+2)).mp g)))
    (w.arcs (i+2)).init
  have b := w.bal i
  unfold left at b
  rw [z,zl] at b
  have k : d (i+2) ≤ (1-t (i+1))^2 := by
    linarith only [b,(w.depth i).1,(intervals (w.arcs i)).2.2.1]
  have c := w.bal (i+1)
  unfold left right at c
  rw [z,a,zl,zr] at c
  have g : 0 ≤ 1-t (i+1) := by
    linarith only [(w.arcs (i+1)).sum,z]
  have l : 1-t (i+1) ≤ e (i+2)^2 := by
    linarith only [h,c,mul_nonneg (w.arcs (i+1)).init g]
  exact k.trans (by rw [show 4=(2:ℕ)*2 by decide,pow_mul]; exact pow_le_pow_left₀ g l 2)

theorem estimate : d (i+2) ≤ (6*(R (p (i+3))/R (p (i+2))))^4 := by
  rcases le_or_gt (d (i+2)) 0 with h|h
  · exact h.trans (by positivity)
  have hn : x (i+2) ≤ 0 := le_of_not_gt (fun g => h.ne' (w.zero _ g))
  have hr := (w.signs (i+2)).resolve_left (not_lt.mpr hn)
  have he := termRoot w (i+2) hr
  have h₀ := DirectRoot.entering (w.cont (i+2)) (nonneg w _) (w.mono _) he (w.rootR _ hr.le)
  have hl : (1:ℝ)/3 ≤ (1-e (i+2))^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.68)
      (show 0.68 ≤ 1-e (i+2) by linarith only [(w.arcs (i+2)).cap]) 2]
  apply (arc w i h).trans
  apply pow_le_pow_left₀ he.1.le _ 4
  rw [← mul_div_assoc,le_div_iff₀ (mass w _)]
  have h₁ := mul_le_mul_of_nonneg_right hl (mul_pos he.1 (mass w (i+2))).le
  linarith only [h₀.1,h₁,(DirectRow.high w (i+3)).2,mul_pos he.1 hr,
    mul_nonpos_of_nonneg_of_nonpos he.1.le hn]

#print axioms arc
#print axioms estimate
end
end Periodic.DirectDepth
