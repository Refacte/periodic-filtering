import FaceMatch
import FaceOrder
namespace Periodic.FaceBounds
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

variable {I : Finset ℕ} {L H : Path}

structure Box (p : ℝ → ℝ) (l r : ℕ) (C : Set ℕ) (I : Finset ℕ) (L H : Path) : Prop where
  loc : ∀ i ∈ I, l < i ∧ i < r ∧ i ∈ C
  sep : ∀ i ∈ I, i-1 ∉ I ∧ i+1 ∉ I
  low : ∀ i ∈ I, 0 < FaceCell.row p L i
  high : ∀ i, l < i → i < r → i ∈ C → i ∉ I →
    0 ≤ Hat.hat p i + 2*L i - H (i-1) - H (i+1)

structure Solution (p : ℝ → ℝ) (l r : ℕ) (I : Finset ℕ) (L H y : Path) : Prop where
  limits : ∀ i, l ≤ i → i ≤ r → L i ≤ y i ∧ y i ≤ H i
  fill : ∀ i ∈ I, y i = (y (i-1)+y (i+1)-Hat.hat p i)/2
  root : ∀ i, l < i → i < r → i ∉ I → reduced p I y i = 0

theorem sandwich (hp : KernelLimit.Regular p) (s : Solution p l r I L H y)
    {i : ℕ} (hl : l < i) (hr : i < r) :
    FaceCell.row p L i ≤ FaceCell.row p y i ∧ FaceCell.row p y i ≤ FaceCell.row p H i := by
  have a := s.limits (i-1) (by omega) (by omega)
  have b := s.limits _ hl.le hr.le
  have c := s.limits (i+1) (by omega) (by omega)
  exact ⟨FaceOrder.mono_row hp i (by omega) a.1 b.1 c.1,
    FaceOrder.mono_row hp i (by omega) a.2 b.2 c.2⟩

theorem verify (hp : KernelLimit.Regular p) (q : Box p l r C I L H)
    (s : Solution p l r I L H y) : Certificate p l r C I y := by
  refine ⟨q.loc,q.sep,?_,s.fill,?_,s.root⟩
  · intro i a b h w
    unfold tapAt Moments.weights
    linarith only [q.high i a b h w,(s.limits _ a.le b.le).1,
      (s.limits (i-1) (by omega) (by omega)).2,(s.limits (i+1) (by omega) (by omega)).2]
  · intro i h
    have v := q.loc i h
    exact (q.low i h).trans_le (sandwich hp s v.1 v.2.1).1

theorem certify (hp : KernelLimit.Regular p) (t : TrueWindow p l r C x z)
    (q : Box p l r C I L H) (s : Solution p l r I L H y)
    (a : x l = y l) (b : x r = y r) {i : ℕ} (hl : l < i) (hr : i < r) :
    (z i < 0 ↔ i ∈ I) ∧
    (i ∈ I → FaceCell.row p L i / 2 ≤ -z i ∧ -z i ≤ FaceCell.row p H i / 2) ∧
    (i ∉ I → z i = 0) := by
  obtain ⟨u,v⟩ := FaceMatch.identify hp t (verify hp q s) a b hl hr
  refine ⟨v,?_,?_⟩
  · intro h
    rw [u,depth,if_pos h]
    obtain ⟨c,d⟩ := sandwich hp s hl hr
    constructor <;> linarith
  · intro h
    exact (t.law.upper _).eq_or_lt.resolve_right (fun w => h (v.mp w))

#print axioms sandwich
#print axioms verify
#print axioms certify
end
end Periodic.FaceBounds
