import DirectInputs
namespace Periodic.DirectCount
noncomputable section
open Physical DirectRow DirectInputs DirectArcs
set_option maxHeartbeats 2100000

/-- At each realizable pole budget, the input consists of unnormalized
unit-cell contact data, density-only estimates and the interpretation
of an active even index as a required coordinate. -/
def Family (N C : ℕ) (D : ℝ) := ∀ n : ℕ, (n+2)/2+1 ≤ N →
  ∃ (p : Cells) (x d t e : Seq), Row p x d t e ∧ x 0 = 0 ∧ d 0 = 0 ∧ Data n p ∧
    ((∀ i ≤ n, D < d (2*(i+1))) → n+1 ≤ C)

variable {N C : ℕ} {D : ℝ}

theorem convert (h : Family N C D) : PeakRecord.Family N C D := by
  intro n hn
  obtain ⟨p,x,d,t,e,w,hx,hd,a,v⟩ := h n hn
  exact ⟨fun i => X d t e (2*i),fun i => d (2*i),inputs w hx hd a,v⟩

theorem sharp (hp : 0 < D) (hu : D ≤ 1/2) (a : Family N C D)
    (rank : C ≤ 2*(N-1)) (hierarchy : C ≠ 0 → D < (1/400:ℝ)^(4^(C-1))) :
    min (2*(N-1)) ⌊RateWidth.width D - 1⌋₊ ≤ C ∧
    min ↑(2*(N-1):ℕ) (RateWidth.width D) - 2 < C ∧
    (C:ℝ) ≤ min ↑(2*(N-1):ℕ) (RateWidth.width D) :=
  PeakRecord.sharp hp hu (convert a) rank hierarchy

#print axioms convert
#print axioms sharp
end
end Periodic.DirectCount
