import LensPath
namespace Periodic.RowLens
open MomentLens
noncomputable section
set_option maxHeartbeats 2400000
variable {x y u a b r : ℝ}

/-- Unshifted left and right moments. The lower endpoint is minus s. -/
def pair (x y : ℝ) : Prop := feasible (x+1/2) (y+1/2)
def edge (x : ℝ) := lo (x+1/2)-1/2

theorem formula (x : ℝ) : edge x = (1-Real.sqrt (1/2-x))^2-1/2 := by
  unfold edge lo
  rw [show 1-(x+1/2) = 1/2-x by ring]

theorem turn (h : pair x y) : pair (-x) (-y) := by
  rcases h with ⟨a,b,c,d,e,f⟩
  unfold pair feasible
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem left (h : pair x y) : |x| ≤ 1/2 :=
  abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2.1]⟩

theorem same (h : |x| ≤ 1/2) : pair x x :=
  diagonal (by linarith only [(abs_le.mp h).1]) (by linarith only [(abs_le.mp h).2])

theorem order (h : -(1/2) ≤ x) (k : x ≤ u) (l : u ≤ 1/2) :
    edge x ≤ edge u :=
  sub_le_sub (LensPath.lo_order (by linarith) (by linarith) (by linarith)) le_rfl

theorem least (h : pair x y) : edge x ≤ y := by
  unfold edge
  linarith only [lower h]

theorem interval (h : |x| ≤ 1/2) :
    pair x y ↔ edge x ≤ y ∧ y ≤ -edge (-x) := by
  constructor
  · intro k
    exact ⟨least k,by linarith only [least (turn k)]⟩
  have hx : 0 ≤ x+1/2 := by linarith only [(abs_le.mp h).1]
  rintro ⟨a,b⟩
  apply bounds hx (by linarith only [(abs_le.mp h).2])
  · unfold edge at a
    linarith
  rw [formula,sub_neg_eq_add,add_comm (1/2:ℝ) x] at b
  unfold hi
  linarith only [Real.sq_sqrt hx,b]

theorem nearest (h : |x| ≤ u) (k : u ≤ 1/2) (hr : |r| ≤ a) (hv : 0 ≤ a+edge u) :
    ∃ y, pair x y ∧ |r-y| ≤ a+edge u := by
  have t := interval (y:=x) (h.trans k) |>.mp (same (h.trans k))
  have m := (abs_le.mp h)
  have l := order (x:=x) (by linarith) m.2 k
  have w := order (x:=-x) (by linarith) (by linarith) k
  have v := abs_le.mp hr
  refine ⟨max (edge x) (r-(a+edge u)), (interval (h.trans k)).mpr
    ⟨le_max_left _ _,max_le (t.1.trans t.2) (by linarith)⟩, abs_le.mpr ⟨?_,?_⟩⟩
  · have e : max (edge x) (r-(a+edge u)) ≤ r+(a+edge u) :=
      max_le (by linarith) (by linarith)
    linarith only [e]
  linarith only [le_max_right (edge x) (r-(a+edge u))]

theorem start (hb : 0 ≤ b) (h : b ≤ a) (hr : |r| ≤ a) :
    ∃ v, |v| ≤ b ∧ |r-v| ≤ a-b := by
  have w := abs_le.mp hr
  refine ⟨max (-b) (r-(a-b)), abs_le.mpr
    ⟨le_max_left _ _,max_le (by linarith) (by linarith)⟩, abs_le.mpr ⟨?_,?_⟩⟩
  · have e : max (-b) (r-(a-b)) ≤ r+(a-b) := max_le (by linarith) (by linarith)
    linarith only [e]
  linarith only [le_max_right (-b) (r-(a-b))]

#print axioms formula
#print axioms turn
#print axioms left
#print axioms same
#print axioms order
#print axioms least
#print axioms interval
#print axioms nearest
#print axioms start
end
end Periodic.RowLens
