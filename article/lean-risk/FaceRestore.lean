import FaceEnergy
namespace Periodic.FaceRestore
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

variable {I : Finset ℕ}

def depth (p : ℝ → ℝ) (I : Finset ℕ) (y : Path) (i : ℕ) :=
  if i ∈ I then FaceCell.row p y i / 2 else 0

def reduced (p : ℝ → ℝ) (I : Finset ℕ) (y : Path) (i : ℕ) :=
  FaceCell.row p y i + depth p I y (i-1) + depth p I y (i+1)

structure Certificate (p : ℝ → ℝ) (l r : ℕ) (C : Set ℕ) (I : Finset ℕ) (y : Path) : Prop where
  locations : ∀ i ∈ I, l < i ∧ i < r ∧ i ∈ C
  isolated : ∀ i ∈ I, i-1 ∉ I ∧ i+1 ∉ I
  gaps : ∀ i, l < i → i < r → i ∈ C → i ∉ I → 0 ≤ tapAt p y i
  eliminate : ∀ i ∈ I, y i = (y (i-1)+y (i+1)-Hat.hat p i)/2
  active : ∀ i ∈ I, 0 < FaceCell.row p y i
  zero : ∀ i, l < i → i < r → i ∉ I → reduced p I y i = 0

theorem vanish (c : Certificate p l r C I y) (i : ℕ) (hi : i ∈ I) :
    tapAt p y i = 0 := by
  unfold tapAt Moments.weights
  rw [c.eliminate i hi]
  ring

theorem full (c : Certificate p l r C I y) :
    KKT p l r C y (depth p I y) := by
  constructor
  · have a : l ∉ I := fun h => lt_irrefl _ (c.locations _ h).1
    have b : r ∉ I := fun h => lt_irrefl _ (c.locations _ h).2.1
    simp [depth,a,b]
  · intro i a b u
    by_cases h : i ∈ I
    · exact (vanish c i h).ge
    exact c.gaps i a b u h
  · intro i _ _
    by_cases h : i ∈ I
    · right
      refine ⟨(c.locations _ h).2.2,?_,vanish c i h⟩
      rw [depth,if_pos h]
      exact half_pos (c.active _ h)
    exact Or.inl (if_neg h)
  · intro i a b
    by_cases h : i ∈ I
    · obtain ⟨s,t⟩ := c.isolated i h
      simp only [depth,if_pos h,if_neg s,if_neg t]
      ring
    have e := c.zero i a b h
    unfold reduced at e
    have v : depth p I y i = 0 := if_neg h
    linarith only [v,e]

structure TrueWindow (p : ℝ → ℝ) (l r : ℕ) (C : Set ℕ) (x z : Path) : Prop where
  law : UniPoint.Limit p x z
  ends : z l = 0 ∧ z r = 0
  taps : feasible p l r C x
  contact : ∀ i, l < i → i < r → z i < 0 → i ∈ C ∧ tapAt p x i = 0

theorem actual (t : TrueWindow p l r C x z) :
    KKT p l r C x (-z) := by
  refine ⟨by simp [t.ends],t.taps,?_,?_⟩
  · intro i a b
    rcases (t.law.upper i).eq_or_lt with h|h
    · left
      simp [h]
    obtain ⟨s,u⟩ := t.contact i a b h
    exact Or.inr ⟨s,neg_pos.mpr h,u⟩
  · intro i a _
    unfold FaceCell.row
    rw [← t.law.bal i (by omega)]
    simp only [Pi.neg_apply]
    ring

#print axioms vanish
#print axioms full
#print axioms actual
end
end Periodic.FaceRestore
