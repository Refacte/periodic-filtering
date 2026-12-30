import MomentLens

namespace Periodic.LensPath
noncomputable section
open MomentLens
set_option maxHeartbeats 2200000

theorem hi_order {x y : ℝ} (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ 1) :
    hi x ≤ hi y := by
  have s : Real.sqrt y ≤ 1 := by
    nlinarith only [Real.sq_sqrt (a.trans b),c]
  have t := Real.sqrt_le_sqrt b
  unfold hi
  linarith only [Real.sq_sqrt a,Real.sq_sqrt (a.trans b),
    mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ 2-Real.sqrt x-Real.sqrt y by linarith)]

theorem lo_order {x y : ℝ} (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ 1) :
    lo x ≤ lo y := by
  have s : Real.sqrt (1-x) ≤ 1 := by
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1-x by linarith),a]
  have t := Real.sqrt_le_sqrt (show 1-y ≤ 1-x by linarith)
  unfold lo
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-- Image of all incoming moments in an interval is exactly one interval. -/
theorem project {a b q : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ 1) :
    (∃ p, a ≤ p ∧ p ≤ b ∧ feasible p q) ↔ lo a ≤ q ∧ q ≤ hi b := by
  constructor
  · rintro ⟨p,u,v,h⟩
    exact ⟨(lo_order ha u h.2.1).trans (lower h),
      (upper h).trans (hi_order h.1 v hb)⟩
  rintro ⟨u,v⟩
  rcases le_total q a with h|h
  · exact ⟨a,le_rfl,ab,bounds ha (ab.trans hb) u
      (h.trans (upper (diagonal ha (ab.trans hb))))⟩
  rcases le_total b q with k|k
  · exact ⟨b,ab,le_rfl,bounds (ha.trans ab) hb
      ((lower (diagonal (ha.trans ab) hb)).trans k) v⟩
  exact ⟨q,h,k,diagonal (ha.trans h) (k.trans hb)⟩

/-- One complete edge of the sparse pass. The predecessor interval is
    [L,H], the new left moment box is [l,h]. R includes multiplier rows. -/
theorem forward {l h L H R q : ℝ}
    (a : 0 ≤ l) (b : h ≤ 1) (hit : max l (R-H) ≤ min h (R-L)) :
    (∃ v p, L ≤ v ∧ v ≤ H ∧ v+p = R ∧ l ≤ p ∧ p ≤ h ∧ feasible p q) ↔
      lo (max l (R-H)) ≤ q ∧ q ≤ hi (min h (R-L)) := by
  rw [← project (a.trans (le_max_left _ _)) hit ((min_le_left _ _).trans b)]
  constructor
  · rintro ⟨v,p,z,t,e,f,g,u⟩
    exact ⟨p,max_le f (by linarith),le_min g (by linarith),u⟩
  rintro ⟨p,z,t,e⟩
  rw [max_le_iff] at z
  rw [le_min_iff] at t
  exact ⟨R-p,p,by linarith only [t.2],by linarith only [z.2],by ring,z.1,t.1,e⟩

theorem backward {a b q p : ℝ} (u : 0 ≤ q) (v : q ≤ 1) :
    (a ≤ p ∧ p ≤ b ∧ feasible p q) ↔
      max a (lo q) ≤ p ∧ p ≤ min b (hi q) := by
  rw [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨c,d,h⟩
    exact ⟨⟨c,lower (swap h)⟩,d,upper (swap h)⟩
  rintro ⟨⟨c,e⟩,d,f⟩
  exact ⟨c,d,swap (bounds u v e f)⟩

/-- Mixing with a constant interior sign creates simultaneous strict slack,
    at least 4t c(1-c) in each quadratic inequality. -/
theorem margin {p q t c : ℝ} (h : feasible p q) (u : 0 ≤ t) (v : t ≤ 1) :
    (1-t)*(p+q)+2*t*c = ((1-t)*p+t*c)+((1-t)*q+t*c) ∧
    (((1-t)*p+t*c)+((1-t)*q+t*c))^2 + 4*t*c*(1-c) ≤ 4*((1-t)*p+t*c) := by
  refine ⟨by ring,?_⟩
  linarith only [mul_le_mul_of_nonneg_left h.2.2.2.2.1 (sub_nonneg.mpr v),
    mul_nonneg (mul_nonneg u (sub_nonneg.mpr v)) (sq_nonneg (p+q-2*c))]

#print axioms hi_order
#print axioms lo_order
#print axioms project
#print axioms forward
#print axioms backward
#print axioms margin
end
end Periodic.LensPath
