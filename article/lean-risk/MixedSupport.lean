import MixedPair
namespace Periodic.MixedSupport
noncomputable section
open Horizon Grid Anchor Set Mixed
set_option maxHeartbeats 1000000
variable {p g : ℝ → ℝ} {A : ℝ} {S : Set ℕ}

def charged (g : ℝ → ℝ) (A : ℝ) : Set ℕ := {j | g j < -(2*A)}

def testCost (p : ℝ → ℝ) (A : ℝ) (y z : Path) : Set ℝ :=
  {v | ∃ R : Path → ℝ, R y ≤ R z ∧ Reversal.valid p A R v}

def fullPrice (p : ℝ → ℝ) (A : ℝ) (S : Set ℕ) :=
  ∃ y z : Path, y ≤ z ∧ (∀ j ∉ S, y j = z j) ∧
    IsLeast (testCost p A y z) (A + value p (1/16))

theorem bound (hp : Normal p) (hA : 0 ≤ A) (S : Set ℕ) :
    best p S A ≤ value p (1/16) := by
  obtain ⟨f,hf,ht⟩ := MixedPair.attained hp hA S
  rw [← ht]
  exact OrderRule.unilateral hp hf.1 hf.2.1 hf.2.2.1

theorem test (hp : Normal p) (hA : 0 ≤ A) (S : Set ℕ) :
    fullPrice p A S ↔ best p S A = value p (1/16) := by
  constructor
  · rintro ⟨y,z,h,he,hl⟩
    obtain ⟨R,hm,hv⟩ := (MixedRule.minimax hp hA S).1
    have ht := hl.2 (show A+best p S A ∈ testCost p A y z from ⟨R,hm y z h he,hv⟩)
    exact le_antisymm (bound hp hA S) (by linarith)
  intro h
  obtain ⟨y,he,hs,hv⟩ := MixedPair.one hp hA S
  rw [h] at hv
  exact ⟨y,-y,he,fun j hj => by rw [Pi.neg_apply,hs j hj,neg_zero],hv⟩

/-- No uniqueness input is needed for the existential characterization. -/
theorem iff_witness (hp : Normal p) (hA : 0 ≤ A) (S : Set ℕ) :
    fullPrice p A S ↔ ∃ g, feasible univ A g ∧ target p g = value p (1/16) ∧
      charged g A ⊆ S := by
  rw [test hp hA]
  constructor
  · intro he
    obtain ⟨f,hf,ht⟩ := MixedPair.attained hp hA S
    refine ⟨f,⟨hf.1,hf.2.1,hf.2.2.1,by simp⟩,ht.trans he,?_⟩
    intro j hj
    by_contra hn
    exact (not_lt.mpr (hf.2.2.2 j hn)) hj
  rintro ⟨f,hf,ht,hs⟩
  refine le_antisymm (bound hp hA S) ?_
  rw [← ht]
  exact Mixed.upper hp ⟨hf.1,hf.2.1,hf.2.2.1,fun j hj => le_of_not_gt (fun h => hj (hs h))⟩

theorem criterion (hp : Normal p) (hA : 0 ≤ A) (hg : feasible univ A g)
    (ht : target p g = value p (1/16))
    (unique : ∀ f, feasible univ A f → target p f = value p (1/16) →
      ∀ j : ℕ, f j = g j) :
    fullPrice p A S ↔ charged g A ⊆ S := by
  rw [iff_witness hp hA]
  refine ⟨?_,fun h => ⟨g,hg,ht,h⟩⟩
  rintro ⟨f,hf,he,hs⟩ j hj
  apply hs
  change f j < -(2*A)
  rw [unique f hf he]
  exact hj

#print axioms bound
#print axioms test
#print axioms iff_witness
#print axioms criterion
end
end Periodic.MixedSupport
