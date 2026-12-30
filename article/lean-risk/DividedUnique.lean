import DividedSolve
namespace Periodic.DividedUnique
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedWeights Periodic.DividedSolve

/-- Uniqueness among polynomials represented by their derivative coefficient table.
The primitive has no pure parameter terms since its spatial degree is at least one. -/
def solves (m : ℕ) (A q : Index → ℝ) : Prop :=
  (∀ b, m ≤ wt b → q b = 0) ∧
  (∀ b, wt b < m → A b - T m q b - q b = 0)

theorem criterion (m : ℕ) (A q : Index → ℝ) : solves m A q ↔ q = Q m A := by
  constructor
  · rintro ⟨high,low⟩
    apply uniqueness
    intro b
    split
    · rename_i h
      exact (sub_eq_zero.mp (low b h)).symm
    · rename_i h
      exact high b (le_of_not_gt h)
  rintro rfl
  refine ⟨fun b h => ?_, fun b h => support m A b h⟩
  exact (equation m A b).trans (if_neg (not_lt.mpr h))

theorem exists_unique (m : ℕ) (A : Index → ℝ) : ∃! q, solves m A q := by
  exact ⟨Q m A,(criterion m A _).2 rfl,fun q => (criterion m A q).1⟩

theorem primitive_degree {m : ℕ} {a : Index} (ha : a ∈ box m) :
    1 ≤ a.1+1 ∧ wt (a.1+1,a.2) ≤ m := by
  rw [inside,wt] at ha
  simp only [wt]
  omega

#print axioms criterion
#print axioms exists_unique
#print axioms primitive_degree
end
end Periodic.DividedUnique
