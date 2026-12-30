import FaceJoin
import FaceForce
namespace Periodic.FaceGap
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

open FaceFill FaceWindow FaceColor FaceFree FaceJoin FaceBounds
variable {I : Finset ℕ} {L H : Path} {c : ℕ → Bool} {a s lo hi : ℝ}

/-- The first retained height is free. Its incoming signed force varies
as a nondecreasing affine function with unknown constant in [lo,hi]. -/
theorem solve (hp : KernelLimit.Regular p)
    (q : Box p l r C I (fill p I L) (fill p I H))
    (h : Alternating p l r I L H c) (k : colored I c l)
    (b : x r ∈ Icc (L r) (H r)) (lr : l < r)
    (a₀ : lo ≤ a) (a₁ : a ≤ hi)
    (u : FaceForce.first p l I hi s (corner c L H (c l)) ≤ 0)
    (v : 0 ≤ FaceForce.first p l I lo s (corner c H L (c l))) :
    ∃ y, x r = y r ∧
      Solution p l r I (fill p I L) (fill p I H) y ∧
      FaceFree.slope p y (depth p I y) l + a + s*y l = 0 := by
  obtain ⟨w,j,e⟩ := FaceColor.solve h.low (FaceForce.cts hp) (FaceForce.mono hp q h k)
    (FaceForce.test h b a₀ a₁ u v)
  refine ⟨fill p I w,?_,⟨?_,relation q.sep,?_⟩,?_⟩
  · have f := e r
    have g : r ∉ I := fun t => lt_irrefl _ (q.loc r t).2.1
    rw [FaceForce.field,if_neg lr.ne',FaceWindow.field,if_pos (Or.inr rfl)] at f
    rw [free g]
    exact (sub_eq_zero.mp f).symm
  · intro i _ _
    exact ⟨FaceFill.mono p I (show L ≤ w from fun n => (j n).1) i,
      FaceFill.mono p I (show w ≤ H from fun n => (j n).2) i⟩
  · intro i a' b' t
    have g := e i
    rw [FaceForce.field,if_neg a'.ne',FaceWindow.field,if_neg (by omega : ¬ (i=l ∨ i=r)),
      if_pos ⟨a',b',t⟩] at g
    exact g
  · have g := e l
    rw [FaceForce.field,if_pos rfl] at g
    exact g

/-- Constant force corresponds to s = 0. For the affine variant set
s = 2/m at the immediately preceding cell in the same scale as x. -/
theorem four (hp : KernelLimit.Regular p) (t : TrueWindow p l r C x z)
    (q : Box p l r C I (fill p I L) (fill p I H))
    (h : Alternating p l r I L H c) (k : colored I c l)
    (b : x r ∈ Icc (L r) (H r)) (hl : 0 < l) (hs : 0 ≤ s)
    (cut : offset p x z l s ∈ Icc lo hi)
    (u : FaceForce.first p l I hi s (corner c L H (c l)) ≤ 0)
    (v : 0 ≤ FaceForce.first p l I lo s (corner c H L (c l)))
    {i : ℕ} (il : l < i) (ir : i < r) :
    (z i < 0 ↔ i ∈ I) ∧
    (i ∈ I → FaceCell.row p (fill p I L) i / 2 ≤ -z i ∧
      -z i ≤ FaceCell.row p (fill p I H) i / 2) ∧
    (i ∉ I → z i = 0) := by
  obtain ⟨_,f,g,w⟩ := solve hp q h k b (il.trans ir) cut.1 cut.2 u v
  exact conclude hp t q g f hl hs w il ir

#print axioms solve
#print axioms four
end
end Periodic.FaceGap
