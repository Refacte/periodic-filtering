import FaceUnique
import FaceRestore
namespace Periodic.FaceMatch
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

variable {I : Finset ℕ}

theorem row_eq (i : ℕ) (a : x (i-1) = y (i-1)) (b : x i = y i)
    (c : x (i+1) = y (i+1)) (hi : 0 < i) :
    FaceCell.row p x i = FaceCell.row p y i := by
  unfold FaceCell.row B A
  rw [Nat.sub_add_cancel hi,a,b,c]

theorem positive (t : TrueWindow p l r C x z) {i : ℕ} (hl : l < i) :
    -z i = max (FaceCell.row p x i) 0 / 2 := by
  have b := t.law.bal i (by omega)
  unfold FaceCell.row
  rcases (t.law.upper i).eq_or_lt with h|h
  · rw [max_eq_right (by linarith only [b,h,t.law.upper (i-1),t.law.upper (i+1)])]
    linarith
  obtain ⟨_,u,v⟩ := t.law.iso i h
  rw [max_eq_left (by linarith only [b,u,v,h])]
  linarith

theorem predicted (q : Certificate p l r C I y) {i : ℕ} (a : l < i) (b : i < r) :
    depth p I y i = max (FaceCell.row p y i) 0 / 2 := by
  by_cases h : i ∈ I
  · rw [max_eq_left (q.active _ h).le,depth,if_pos h]
  have nn (j : ℕ) : 0 ≤ depth p I y j := by
    unfold depth
    split
    · rename_i w
      exact (half_pos (q.active _ w)).le
    exact le_rfl
  have e := q.zero i a b h
  unfold reduced at e
  rw [max_eq_right (by linarith only [e,nn (i-1),nn (i+1)]),depth,if_neg h,zero_div]

theorem identify (hp : KernelLimit.Regular p) (t : TrueWindow p l r C x z)
    (q : Certificate p l r C I y) (a : x l = y l) (b : x r = y r)
    {i : ℕ} (hl : l < i) (hr : i < r) :
    -z i = depth p I y i ∧ (z i < 0 ↔ i ∈ I) := by
  have eq := FaceUnique.compare hp t.law (actual t) (full q) a b (hl.trans hr)
  have s : FaceCell.row p x i = FaceCell.row p y i :=
    row_eq i (eq _ (by omega) (by omega)) (eq _ hl.le hr.le)
      (eq _ (by omega) (by omega)) (by omega)
  have e : -z i = depth p I y i := by
    rw [positive t hl,s,predicted q hl hr]
  refine ⟨e,?_⟩
  rw [← neg_pos,e,depth]
  split
  · rename_i h
    exact iff_of_true (half_pos (q.active _ h)) h
  · rename_i h
    exact iff_of_false (lt_irrefl _) h

#print axioms row_eq
#print axioms positive
#print axioms predicted
#print axioms identify
end
end Periodic.FaceMatch
