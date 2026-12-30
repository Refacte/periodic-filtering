import PeakHigh
import PeakScalar
import PeakLow
namespace Periodic.PeakPoint
noncomputable section
open PeakBase PeakHigh PeakLow PeakScalar Real
set_option maxHeartbeats 2800000

/-- At the physical knot j with positive drop, V is the previous even
quantity X_{j-2}. Both heights x,y and the auxiliary upper density Q
have been divided by m_j. -/
structure Site (m : ℕ) (V X d : ℝ) : Prop where
  data : ∃ L r t e a x y Q : ℝ,
    0 < L ∧ L ≤ 17*gap m ∧ 0 ≤ r ∧ r ≤ 1.03*b m ∧
    0 ≤ V+d ∧ d ≤ (6*r)^4 ∧ X^4 ≤ 625*(V+d) ∧
    a ≤ 2*√(V+d)+2*(V+d) ∧ 0 ≤ t ∧ t ≤ a ∧ 0 ≤ e ∧ e^2 ≤ a ∧
    X ≤ 2*e+t^2+d ∧ y ≤ cap m*(1.03*b m) ∧
    (X ≤ 0.0021 → 0.67*b m ≤ y ∧ (1-t)*x ≤ t*9*L ∧
      e*((1-e)^2-x) ≤ y*(1-e) ∧ y*(1-e) ≤ e*(1-x)) ∧
    0 ≤ Q ∧ Q ≤ 9*L^2 ∧
    (x < 0 → ∃ v : ℝ, 0 < v ∧ v ≤ √(V+d) ∧ (v ≤ 1/L → -x ≤ v*Q))

theorem result {m : ℕ} {V X d : ℝ} (s : Site m V X d) (prev : V ≤ 2.2/64*b m^4) :
    X ≤ fac m*b m ∧ b m^4/128 < d := by
  obtain ⟨L,r,t,e,a,x,y,Q,lp,le,rp,ru,hz,hd,h4,ha,ht,ta,he,ea,hx,hy,w,_,qu,f⟩ := s.data
  obtain ⟨p,q,_⟩ := small m
  obtain ⟨d1,d2⟩ := fourth p rp ru hd prev
  obtain ⟨sx,st,se⟩ := window p q hz d2 h4 ha ta ea
  obtain ⟨yl,xt,eye,yee⟩ := w sx
  have yp : 0 ≤ y := by linarith only [yl,p]
  have lx := product le
  have xu := largeRoot p q lp lx st xt
  have we := entering q he se xu yp eye
  refine ⟨propagate hy we ht st (by linarith only [d1,hx]),PeakScalar.lower p prev ?_⟩
  by_contra! hu
  obtain ⟨se',sq⟩ := deficit p q hz hu ha ea
  have xn : -x ≤ 0.002 := by
    by_cases neg : x < 0
    · obtain ⟨v,vp,ve,vf⟩ := f neg
      obtain ⟨sv,hv⟩ := close p q lp lx vp.le (ve.trans sq.le) qu
      exact (vf sv).trans hv
    · linarith only [neg]
  exact conflict p q he se' xn yee yl

#print axioms result
end
end Periodic.PeakPoint
