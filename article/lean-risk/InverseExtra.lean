import InverseGroups
namespace Periodic.InverseExtra
noncomputable section
open InverseRates InverseMass InverseSite InverseRatio InverseDepth InverseGroups
set_option maxHeartbeats 2300000

def T (w : List Block) (i : ℕ) := mass w (i-3) / mass w (i-3+1)

/-- Consequences of the inward arc inequalities for a positive even depression. -/
def Jump (w : List Block) (i : ℕ) :=
  ∃ b H : ℝ, 0 ≤ b ∧ b ≤ 5*q w i ∧ H ≤ b^4 ∧ 1.75 < H*T w i

theorem single {a : Block} {p l : List Block}
    (hl : ∀ t ∈ l, a.r+2 ≤ t.r) (hp : ∀ t ∈ p, t.r+4 ≤ a.r)
    (ha : a.pair = false) (jump : Jump (p++a::l) a.r) : False := by
  obtain ⟨b,H,h,hb,hh,hj⟩ := jump
  have f : rate (a::l) = gap (rate l)+1 := by simp [rate,speed,ha]
  have g := (before (p:=p) hl (by omega : a.r-3 ≤ a.r)
    (fun t h => by have := hp t h; omega)).1
  rw [f,pow_succ] at g
  have k := (crossing (p:=p) (l:=l) (a:=a)
    (fun t h => by have := hp t h; omega)
    (fun t h => by have := hl t h; omega)).2
  apply EvenDepth.exclude h hb k hh _ _ _ hj
  · exact (div_pos (pos _ _) (pos _ _)).le
  · rw [T,bit]
    have v := pos (p++a::l) (a.r-3+1)
    field_simp
    linarith only [g]
  · have := InverseRates.lower l
    exact anti (by unfold gap; omega : 55 ≤ gap (rate l))

#print axioms single
end
end Periodic.InverseExtra
