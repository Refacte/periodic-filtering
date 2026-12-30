import InverseGreedy
namespace Periodic.InverseFinal
noncomputable section
open InverseRates InverseResult InverseList InverseSite InverseGreedy PoleMom
set_option maxHeartbeats 2300000

def speeds : List Block → List ℕ
  | [] => [8]
  | a::l => rate (a::l) :: speeds l

theorem distinct (w : List Block) :
    (speeds w).length = w.length + 1 ∧ (speeds w).Pairwise (· > ·) ∧
    ∀ j ∈ speeds w, 8 ≤ j ∧ j ≤ rate w := by
  induction w with
  | nil => simp [speeds,rate]
  | cons a l ih =>
    have b := (growth a l).1
    rw [speeds,List.length_cons,List.length_cons,ih.1,List.pairwise_cons]
    refine ⟨rfl,⟨?_,ih.2.1⟩,?_⟩
    · exact fun j h => lt_of_le_of_lt (ih.2.2 j h).2 b
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact ⟨lower _,le_rfl⟩
    · exact ⟨(ih.2.2 j h).1,(ih.2.2 j h).2.trans b.le⟩

/-- The analytic transfer is represented by Data for the constructed
bank and by moment jumps at the requested sites for every competitor. -/
theorem inverse (x : List ℕ) (valid : ∀ i ∈ x, 2 ≤ i ∧ Even i)
    (inc : x.Pairwise (fun i j => i+2 ≤ j)) :
    ∃ w, Built x w ∧
      (∀ D X, Data w D X → ∀ width, 0 ≤ width → width ≤ bit (16*4^x.length) →
        ∀ i, width < D i ↔ i ∈ x) ∧
      (∀ (n : ℕ) (c r : Fin n → ℝ), (∀ i, 0 ≤ c i) → (∀ i, 0 ≤ r i) →
        (∀ a, 0 < m c r a) →
        (∀ i ∈ x, 16*R c r (i+1) ≤ R c r (max 1 (i-2))) →
        (speeds w).length ≤ n) := by
  obtain ⟨w,b⟩ := build x valid inc
  refine ⟨w,b,?_,?_⟩
  · intro D X v width lo hi i
    rw [← b.2.1] at hi
    exact (realize (layout b.1) v lo hi i).trans (b.2.2 i)
  · intro n c r hc hr hm h
    rw [(distinct w).1]
    simpa only [Fintype.card_fin] using
      least hc hr hm b.1 (fun i hi => h i ((b.2.2 i).mp hi))

#print axioms distinct
#print axioms inverse
end
end Periodic.InverseFinal
