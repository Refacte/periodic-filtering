import FaceEqual
import FaceBounds
namespace Periodic.FaceJoin
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

open FaceFree FaceBounds
variable {I : Finset ℕ} {L H : Path} {s : ℝ}

def offset (p : ℝ → ℝ) (x z : Path) (l : ℕ) (s : ℝ) :=
  B (cells p) x (l-1) - z (l-1) - s*x l

theorem initial (t : TrueWindow p l r C x z) (hl : 0 < l) (s : ℝ) :
    slope p x (-z) l + offset p x z l s + s*x l = 0 := by
  unfold FaceFree.slope offset
  simp only [Pi.neg_apply]
  linarith only [t.law.bal l hl,t.ends.1]

theorem identify (hp : KernelLimit.Regular p) (t : TrueWindow p l r C x z)
    (q : Certificate p l r C I y) (b : x r = y r) (h : 0 < l)
    (hs : 0 ≤ s) (hy : slope p y (depth p I y) l + offset p x z l s + s*y l = 0)
    {i : ℕ} (hl : l < i) (hr : i < r) :
    -z i = depth p I y i ∧ (z i < 0 ↔ i ∈ I) := by
  have eq := FaceEqual.same hp t.law (actual t) (full q) b (hl.trans hr) hs (initial t h s) hy
  have u : FaceCell.row p x i = FaceCell.row p y i :=
    FaceMatch.row_eq i (eq _ (by omega) (by omega)) (eq _ hl.le hr.le)
      (eq _ (by omega) (by omega)) (by omega)
  have e : -z i = depth p I y i := by
    rw [FaceMatch.positive t hl,u,FaceMatch.predicted q hl hr]
  refine ⟨e,?_⟩
  rw [← neg_pos,e,depth]
  split
  · rename_i a
    exact iff_of_true (half_pos (q.active _ a)) a
  · rename_i a
    exact iff_of_false (lt_irrefl _) a

theorem conclude (hp : KernelLimit.Regular p) (t : TrueWindow p l r C x z)
    (q : Box p l r C I L H) (w : Solution p l r I L H y)
    (b : x r = y r) (h : 0 < l)
    (hs : 0 ≤ s) (hy : slope p y (depth p I y) l + offset p x z l s + s*y l = 0)
    {i : ℕ} (hl : l < i) (hr : i < r) :
    (z i < 0 ↔ i ∈ I) ∧
    (i ∈ I → FaceCell.row p L i / 2 ≤ -z i ∧ -z i ≤ FaceCell.row p H i / 2) ∧
    (i ∉ I → z i = 0) := by
  obtain ⟨u,v⟩ := identify hp t (verify hp q w) b h hs hy hl hr
  refine ⟨v,?_,?_⟩
  · intro j
    rw [u,depth,if_pos j]
    obtain ⟨v₁,v₂⟩ := sandwich hp w hl hr
    constructor <;> linarith
  · intro j
    exact (t.law.upper _).eq_or_lt.resolve_right (fun g => j (v.mp g))

#print axioms initial
#print axioms identify
#print axioms conclude
end
end Periodic.FaceJoin
