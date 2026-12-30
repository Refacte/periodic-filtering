import InverseRatio
import InverseDepth
namespace Periodic.InverseGroups
noncomputable section
open InverseRates InverseMass InverseSite InverseRatio InverseDepth
set_option maxHeartbeats 2300000

structure Moment (w : List Block) (i d L : ℕ) : Prop where
  large : 8 ≤ d
  slow : 8 ≤ L
  fast : L ≤ 7*d
  drop : q w (i-2) ≤ 4*bit (4*d+23)
  recover : bit d/4 ≤ q w i
  length : mass w (i-1) ≤ 4*2^L * mass w i
  cost : 4*d+17 ≤ rate w

theorem monotone (p l : List Block) : rate l ≤ rate (p++l) := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => exact ih.trans (growth a _).1.le

variable {a : Block} {p l : List Block}
variable (hl : ∀ t ∈ l, a.r+2 ≤ t.r)
include hl

theorem last (hp : ∀ t ∈ p, t.r < a.r) :
    Moment (p++a::l) (a.r+2) (rate l) (rate l) := by
  have f := (crossing hp (fun t h => (Nat.le_succ _).trans (hl t h))).2
  have g : ∀ i : ℕ, a.r < i → i ≤ a.r+2 →
      mass (p++a::l) i ≤ 4*2^rate l * mass (p++a::l) (i+1) ∧
      bit (rate l)/4 ≤ q (p++a::l) i := by
    intro i u v
    rw [show p++a::l=(p++[a])++l by simp]
    refine low (u:=p++[a]) (t:=l) rfl ?_ (fun t h => v.trans (hl t h)) (InverseRatio.next l i)
    intro t h
    simp only [List.mem_append,List.mem_singleton] at h
    rcases h with h|rfl
    · exact (hp t h).trans u
    · exact u
  refine ⟨InverseRates.lower _,InverseRates.lower _,by omega,?_,(g _ (by omega) le_rfl).2,
    (g (a.r+1) (by omega) (by omega)).1,?_⟩
  · simpa only [Nat.add_sub_cancel_right] using f
  · have u := (growth a l).2.1.trans (monotone p (a::l))
    unfold gap at u
    omega

theorem before {i : ℕ} (hi : i ≤ a.r) (hp : ∀ t ∈ p, t.r < i) :
    mass (p++a::l) i ≤ 4*2^rate (a::l) * mass (p++a::l) (i+1) ∧
    bit (rate (a::l))/4 ≤ q (p++a::l) i := by
  refine low (u:=p) (t:=a::l) rfl hp ?_ (InverseRatio.next _ i)
  intro t h
  rcases List.mem_cons.mp h with h|h
  · subst t; exact hi
  · have := hl t h
    omega

theorem pair (ha : a.pair = true) (hr : 2 ≤ a.r) (hp : ∀ t ∈ p, t.r+4 ≤ a.r) :
    Moment (p++a::l) a.r (gap (rate l)) (rate (a::l)) := by
  have u : ∀ t ∈ p, t.r < a.r-1 := by
    intro t h
    have := hp t h
    omega
  have v : ∀ t ∈ a::l, a.r-2+1 ≤ t.r := by
    intro t h
    rcases List.mem_cons.mp h with h|h
    · subst t; omega
    · have := hl t h
      omega
  have k : rate (a::l) = 4*gap (rate l)+23 := by simp [rate,speed,ha]
  refine ⟨by unfold gap; omega,InverseRates.lower _,(growth a l).2.2,?_,?_,?_,?_⟩
  · rw [← k]
    exact high (u:=p) (t:=a::l) rfl (fun t h => by have := u t h; omega) v
      (InverseRatio.next _ _)
  · exact (crossing (fun t h => by have := hp t h; omega)
      (fun t h => by have := hl t h; omega)).1
  · simpa only [Nat.sub_add_cancel (show 1 ≤ a.r by omega)] using
      (before hl (by omega : a.r-1 ≤ a.r) u).1
  · have := monotone p (a::l)
    omega

#print axioms monotone
#print axioms last
#print axioms before
#print axioms pair
end
end Periodic.InverseGroups
