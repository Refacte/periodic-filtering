import FaceColor
import FaceMirror
import FaceBounds
namespace Periodic.FaceWindow
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

open FaceFill FaceBounds FaceColor
variable {I : Finset ℕ} {L H : Path} {c : ℕ → Bool}

def field (p : ℝ → ℝ) (l r : ℕ) (I : Finset ℕ) (x : Path) (i : ℕ) (v : Path) :=
  if i = l ∨ i = r then v i - x i
  else if l < i ∧ i < r ∧ i ∉ I then reduced p I (fill p I v) i else 0

structure Alternating (p : ℝ → ℝ) (l r : ℕ) (I : Finset ℕ)
    (L H : Path) (c : ℕ → Bool) : Prop where
  low : L ≤ H
  colors : ∀ i, l < i → i < r → i ∉ I → colored I c i
  signs : ∀ i, l < i → i < r → i ∉ I →
    reduced p I (fill p I (corner c L H (c i))) i ≤ 0 ∧
    0 ≤ reduced p I (fill p I (corner c H L (c i))) i

theorem cts (hp : KernelLimit.Regular p) (i : ℕ) :
    Continuous (field p l r I x i) := by
  unfold field
  by_cases h : i = l ∨ i = r
  · simp only [if_pos h]
    exact (continuous_apply i).sub continuous_const
  simp only [if_neg h]
  by_cases t : l < i ∧ i < r ∧ i ∉ I
  · simp only [if_pos t]
    exact (FaceOrder.cts_reduced hp I i).comp (FaceFill.cts p I)
  simp only [if_neg t]
  exact continuous_const

theorem order (hp : KernelLimit.Regular p)
    (q : FaceBounds.Box p l r C I (fill p I L) (fill p I H))
    (s : Alternating p l r I L H c) :
    colorMono c (field p l r I x) := by
  intro i u v h a
  unfold field
  split
  · rw [h]
  split
  · rename_i b
    refine FaceMirror.order hp (by omega) b.2.2 ?_ (s.colors i b.1 b.2.1 b.2.2) h a
    intro j e
    exact ⟨Nat.zero_lt_of_lt (q.loc j e).1,q.sep j e⟩
  exact le_rfl

theorem test (s : Alternating p l r I L H c)
    (a : x l ∈ Icc (L l) (H l)) (b : x r ∈ Icc (L r) (H r)) :
    tests c L H (field p l r I x) := by
  intro i
  by_cases k : i = l ∨ i = r
  · have h : x i ∈ Icc (L i) (H i) := by rcases k with h|h <;> subst i <;> assumption
    simp only [field,if_pos k,corner,ite_true]
    exact ⟨sub_nonpos.mpr h.1,sub_nonneg.mpr h.2⟩
  simp only [field,if_neg k]
  by_cases u : l < i ∧ i < r ∧ i ∉ I
  · simp only [if_pos u]
    exact s.signs i u.1 u.2.1 u.2.2
  simp [u]

theorem solve (hp : KernelLimit.Regular p)
    (q : FaceBounds.Box p l r C I (fill p I L) (fill p I H))
    (s : Alternating p l r I L H c) (a : x l ∈ Icc (L l) (H l))
    (b : x r ∈ Icc (L r) (H r)) :
    ∃ y, x l = y l ∧ x r = y r ∧
      Solution p l r I (fill p I L) (fill p I H) y := by
  obtain ⟨v,h,e⟩ := FaceColor.solve s.low (cts hp) (order hp q s) (test s a b)
  have endpoint (i : ℕ) (j : i=l ∨ i=r) : x i = fill p I v i := by
    have w : i ∉ I := by
      intro z
      have f := q.loc i z
      omega
    have m := e i
    rw [field,if_pos j] at m
    rw [free w]
    exact (sub_eq_zero.mp m).symm
  refine ⟨fill p I v,endpoint _ (Or.inl rfl),endpoint _ (Or.inr rfl),
    ⟨?_,relation q.sep,?_⟩⟩
  · intro i _ _
    exact ⟨FaceFill.mono p I (show L ≤ v from fun j => (h j).1) i,
      FaceFill.mono p I (show v ≤ H from fun j => (h j).2) i⟩
  · intro i a₁ b₁ t
    have g := e i
    rw [field,if_neg (by omega : ¬ (i=l ∨ i=r)),if_pos ⟨a₁,b₁,t⟩] at g
    exact g

/-- Two alternating tests, an all-low and an all-high test suffice.
Only the endpoints of the true window need a priori height bounds. -/
theorem four (hp : KernelLimit.Regular p) (t : TrueWindow p l r C x z)
    (q : FaceBounds.Box p l r C I (fill p I L) (fill p I H))
    (s : Alternating p l r I L H c) (a : x l ∈ Icc (L l) (H l))
    (b : x r ∈ Icc (L r) (H r)) {i : ℕ} (hl : l < i) (hr : i < r) :
    (z i < 0 ↔ i ∈ I) ∧
    (i ∈ I → FaceCell.row p (fill p I L) i / 2 ≤ -z i ∧
      -z i ≤ FaceCell.row p (fill p I H) i / 2) ∧
    (i ∉ I → z i = 0) := by
  obtain ⟨_,u,v,w⟩ := solve hp q s a b
  exact certify hp t q w u v hl hr

#print axioms cts
#print axioms order
#print axioms test
#print axioms solve
#print axioms four
end
end Periodic.FaceWindow
