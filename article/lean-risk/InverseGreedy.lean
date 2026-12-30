import InverseList
namespace Periodic.InverseGreedy
noncomputable section
open InverseRates InverseResult InverseList InverseSite
set_option maxHeartbeats 2400000

def Built (x : List ℕ) (w : List Block) :=
  Ordered w ∧ size w = x.length ∧ ∀ i, Requested w i ↔ i ∈ x

theorem add {s l : List ℕ} {w : List Block} (a : Block)
    (ev : Even a.r) (lo : 2 ≤ first a)
    (len : s.length = if a.pair then 2 else 1)
    (loc : ∀ i, i = a.r+2 ∨ (a.pair = true ∧ i = a.r) ↔ i ∈ s)
    (far : ∀ j ∈ l, first a+4 ≤ j) (ih : Built l w) :
    Built (s++l) (a::w) := by
  obtain ⟨g,f,h⟩ := ih
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with e|e
    · subst b; exact ev
    · exact g.ev b e
  · intro b hb
    rcases List.mem_cons.mp hb with e|e
    · subst b; exact lo
    · exact g.start b e
  · rw [List.pairwise_cons]
    refine ⟨?_,g.sep⟩
    intro b hb
    apply far
    apply (h _).mp
    refine ⟨b,hb,?_⟩
    unfold first
    split
    · exact Or.inr ⟨by assumption,rfl⟩
    · exact Or.inl rfl
  · rw [size,List.length_append,len,f,Nat.add_comm]
  · intro i
    rw [List.mem_append,← loc,← h]
    unfold Requested
    simp only [List.mem_cons]
    grind

theorem empty : Built [] [] := by
  refine ⟨⟨by simp,by simp,by simp⟩,rfl,?_⟩
  simp [Requested]

theorem single (j : ℕ) (hj : 2 ≤ j) (e : Even j)
    {l : List ℕ} {w : List Block} (far : ∀ i ∈ l, j+4 ≤ i)
    (ih : Built l w) : Built (j::l) (⟨j-2,false⟩::w) := by
  have eq : j-2+2=j := by omega
  apply add (s:=[j]) _ _ _ rfl _ _ ih
  · change Even (j-2)
    rw [Nat.even_iff] at e ⊢
    omega
  · simpa [first,eq] using hj
  · simp [eq]
  · simpa [first,eq] using far

theorem build (x : List ℕ) (valid : ∀ i ∈ x, 2 ≤ i ∧ Even i)
    (inc : x.Pairwise (fun i j => i+2 ≤ j)) :
    ∃ w, Built x w := by
  generalize hn : x.length = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases x with
    | nil => exact ⟨[],empty⟩
    | cons i l =>
      obtain ⟨hi,ei⟩ := valid i (by simp)
      cases l with
      | nil => exact ⟨_,single i hi ei (by simp) empty⟩
      | cons j t =>
        have v : ∀ k ∈ j::t, 2 ≤ k ∧ Even k :=
          fun k hk => valid k (List.mem_cons_of_mem _ hk)
        rw [List.pairwise_cons] at inc
        have u := List.pairwise_cons.mp inc.2
        simp only [List.length_cons] at hn
        by_cases e : j = i+2
        · subst j
          obtain ⟨w,g⟩ := ih t.length (by omega) t
            (fun k hk => v k (List.mem_cons_of_mem _ hk)) u.2 rfl
          refine ⟨⟨i,true⟩::w,?_⟩
          apply add (s:=[i,i+2]) ⟨i,true⟩ ei hi rfl _ _ g
          · simp [or_comm]
          · exact u.1
        · obtain ⟨w,g⟩ := ih (j::t).length (by simp only [List.length_cons]; omega)
            (j::t) v inc.2 rfl
          refine ⟨_,single i hi ei ?_ g⟩
          have b := inc.1 j (by simp)
          have c := (v j (by simp)).2
          rw [Nat.even_iff] at c ei
          intro k hk
          rcases List.mem_cons.mp hk with rfl|h
          · omega
          · have := u.1 k h
            omega

#print axioms add
#print axioms empty
#print axioms single
#print axioms build
end
end Periodic.InverseGreedy
