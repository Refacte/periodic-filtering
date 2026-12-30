import InverseResult
import EvenRank
namespace Periodic.InverseList
noncomputable section
open InverseRates InverseResult PoleMom
set_option maxHeartbeats 2300000

def first (a : Block) := if a.pair then a.r else a.r+2

structure Ordered (w : List Block) : Prop where
  ev : ∀ a ∈ w, Even a.r
  start : ∀ a ∈ w, 2 ≤ first a
  sep : w.Pairwise (fun a b => first a + 4 ≤ first b)

theorem span (a : Block) : a.r ≤ first a ∧ first a ≤ a.r+2 := by
  unfold first
  split <;> omega

variable {w : List Block}

theorem layout (g : Ordered w) : Layout w := by
  have s (p : List Block) (a : Block) (l : List Block) (u : w=p++a::l) :
      (∀ t ∈ p, first t+4 ≤ first a) ∧ (∀ t ∈ l, first a+4 ≤ first t) := by
    have h := g.sep
    rw [u,List.pairwise_append,List.pairwise_cons] at h
    exact ⟨fun t ht => h.2.2 t ht a (by simp),h.2.1.1⟩
  refine ⟨g.ev,?_,?_,?_,?_⟩
  · intro a ha e
    simpa only [first,e,if_true] using g.start a ha
  · intro p a l u t ht
    have := (s p a l u).2 t ht
    have v := span a
    have k := span t
    omega
  · intro p a l u t ht
    have := (s p a l u).1 t ht
    have v := span a
    have k := span t
    omega
  · intro p a l u e t ht
    have j := (s p a l u).1 t ht
    simp only [first,e,if_true] at j
    have k := span t
    unfold first at k
    omega

theorem least {ι : Type*} [Fintype ι] {c r : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 ≤ r i) (hm : ∀ a, 0 < m c r a)
    (g : Ordered w)
    (h : ∀ i, Requested w i → 16*R c r (i+1) ≤ R c r (max 1 (i-2))) :
    w.length + 1 ≤ Fintype.card ι := by
  let f (j : ℕ) := if h : j < w.length then first w[j] else 0
  apply EvenRank.separated hc hr hm f
  · intro j hj
    rw [show f j = first w[j] by simp [f,hj]]
    exact g.start _ (List.getElem_mem hj)
  · intro j hj
    have k : j < w.length := by omega
    simp only [f,dif_pos hj,dif_pos k]
    exact List.pairwise_iff_getElem.mp g.sep j (j+1) k hj (by omega)
  · intro j hj
    simp only [f,dif_pos hj]
    apply h
    refine ⟨w[j],List.getElem_mem hj,?_⟩
    unfold first
    split
    · exact Or.inr ⟨by assumption,rfl⟩
    · exact Or.inl rfl

#print axioms span
#print axioms layout
#print axioms least
end
end Periodic.InverseList
