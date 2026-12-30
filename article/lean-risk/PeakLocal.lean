import PeakArcs
import PeakHeight
namespace Periodic.PeakLocal
noncomputable section
open PeakBase PeakBridge PeakHeight PoleLoss Real
set_option maxHeartbeats 2800000

variable {N m : ℕ} {p : PeakBridge.Grid N} {V X d : ℝ}

/-- The heights and density bound are divided by the moment at the
current physical knot. Use a signed root inequality whenever the
previous knot is within the displacement window. -/
structure Contact (p : PeakBridge.Grid N) (m : ℕ) (V X d : ℝ) : Prop where
  data : ∃ a f t e r s x y Q : ℝ,
    Block a f t e (V+d) d ∧ X = right t e+d ∧ PeakArcs.Next X r s ∧
    d ≤ (6*ratio p (2*m+2))^4 ∧ Ceiling p m y ∧ Bottom p m r s y ∧
    0 ≤ Q ∧ Q ≤ 9*speed m^2 ∧
    (0 < y → 0 < x → (1-t)*x ≤ t*9*speed m) ∧
    (0 < y → e*((1-e)^2-x) ≤ y*(1-e) ∧ y*(1-e) ≤ e*(1-x)) ∧
    (x < 0 → 0 < y ∧ f = 0 ∧ 0 < 1-a ∧
      ∃ v z : ℝ, v ≤ z+Q/2+2*x-y ∧
      (1-a ≤ 1/speed m → (1-a)*(z-(1-a)*Q)+a*(-x) ≤ (1-a)*v))

theorem point (hd : 2*m+2 ≤ 4*N+1) (h : Contact p m V X d) :
    PeakPoint.Site m V X d := by
  obtain ⟨a,f,t,e,r,s,x,y,Q,g,hx,j,dep,cy,by',ql,qu,xt,ey,neg⟩ := h.data
  obtain ⟨lp,lu⟩ := PeakBridge.scale m
  obtain ⟨rl,ru⟩ := primary p hd
  have hz := g.nonneg.trans g.sub
  obtain ⟨ha,ht,he⟩ := PeakArcs.upper g
  refine ⟨⟨speed m,ratio p (2*m+2),t,e,left t e,x,y,Q,
    lp,lu,(mul_nonneg (by norm_num) (PeakBase.small m).1.le).trans rl,ru,
    hz,dep,by rw [hx];exact PoleLoss.upper g,ha,g.cur.init,ht,g.cur.term,he,
    ?_,top hd cy,?_,ql,qu,?_⟩⟩
  · rw [hx]
    unfold right
    linarith only [sq_nonneg e]
  · intro hsm
    obtain ⟨ht',he'⟩ := PeakArcs.ranges j hsm
    have yl := bottom hd by' ht' he'
    have yp := (mul_pos (by norm_num) (PeakBase.small m).1).trans_le yl
    refine ⟨yl,?_,ey yp⟩
    rcases le_or_gt x 0 with a'|x'
    · have tp := g.cur.init
      exact (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-t by
        linarith only [g.cur.sum,g.cur.term]) a').trans (by positivity)
    exact xt yp x'
  · intro xn
    obtain ⟨yp,hf,hg,v,z,tap,root⟩ := neg xn
    exact PeakArcs.negative g xn ql yp hf hg tap root

#print axioms point
end
end Periodic.PeakLocal
