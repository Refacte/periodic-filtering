import PoleTurn
import PoleEnd
namespace Periodic.PeakArcs
noncomputable section
open PoleLoss Real
set_option maxHeartbeats 2600000

variable {a b t e r s c f u v z Q x y Z X d : ℝ}

theorem upper (h : Block a b t e Z d) :
    left t e ≤ 2*√Z + 2*Z ∧ t ≤ left t e ∧ e^2 ≤ left t e := by
  have hz := h.nonneg.trans h.sub
  have hu : 1-right a b ≤ 2*√Z := by
    by_contra! bad
    have j := pow_lt_pow_left₀ bad (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow,sq_sqrt hz] at j
    linarith only [j,h.first,(transfer h.prev).2.1]
  refine ⟨by linarith only [h.second,h.sub,hu],?_,(transfer h.cur).2.2⟩
  unfold left
  linarith only [sq_nonneg e,mul_nonneg h.cur.init (show 0 ≤ 1-t by
    linarith only [h.cur.sum,h.cur.term])]

/-- At a nonpositive initial height the preceding root is close to the
knot. Tap and root comparisons here are normalized by m_j. -/
theorem negative (h : Block a b t e Z d) (hx : x < 0)
    (hq : 0 ≤ Q) (hy : 0 < y) (hb : b=0) (ha : 0 < 1-a)
    (tap : v ≤ z+Q/2+2*x-y)
    {L : ℝ} (root : 1-a ≤ 1/L →
      (1-a)*(z-(1-a)*Q) + a*(-x) ≤ (1-a)*v) :
    ∃ w : ℝ, 0 < w ∧ w ≤ √Z ∧ (w ≤ 1/L → -x ≤ w*Q) := by
  have hz := h.nonneg.trans h.sub
  have p := h.first
  unfold left at p
  rw [hb] at p
  refine ⟨1-a,ha,?_,?_⟩
  · by_contra! k
    have j := pow_lt_pow_left₀ k (sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [sq_sqrt hz] at j
    linarith only [p,j]
  intro g
  have j := PoleEnd.previous ha hq hy (by
    rw [show 1-(1-a)=a by ring]; exact root g) tap
  rw [max_eq_right (neg_nonneg.mpr hx.le)] at j
  exact j

/-- Input data on the two cells following the current cell. -/
structure Next (X r s : ℝ) : Prop where
  arcs : Arcs r s
  energy : 1-left r s ≤ X+0.0017
  tail : ∃ c f u z : ℝ, Arcs c f ∧ 0 ≤ u ∧ u ≤ 0.312 ∧
    (0 < s → left c f ≤ 1-right r s) ∧
    (0 < s → z < 0 → 1 ≤ c^2+u^2) ∧
    (0 < r → 0 < s → 0 ≤ z → s*(1-r) ≤ c*(1-f))

theorem ranges (a : Next X r s) (h : X ≤ 0.0021) : 0.827 < r ∧ s < 0.16 := by
  obtain ⟨_,_,_,_,g,h₀,h₁,h₂,h₃,h₄⟩ := a.tail
  exact PoleTurn.turn a.arcs g h₀ h₁ a.energy h h₂ h₃ h₄

#print axioms upper
#print axioms negative
#print axioms ranges
end
end Periodic.PeakArcs
