import Machine

/-! The one-pass scalar filter. The i+1 equation of feed uses just the current
input row, the index and the previous registers. The fuel checks are guards.
The proof below shows exhaustion is impossible under the input assumptions. -/

open Finset Filter136.Taut
namespace Periodic.Corridor
noncomputable section
set_option maxHeartbeats 1900000

structure Reg (Q : Type) where
  live : Live Q
  prod : ℝ
  sum : ℝ
  base : ℝ

def Reg.out {Q} (w : Reg Q) := w.base - w.prod*w.live.score

def feed {Q} (o : Ops Q) (r b q : Path) (B z : ℝ) : ℕ → Option (Reg Q)
  | 0 => some ⟨⟨o.empty,0,0,0,0⟩,1,0,z⟩
  | i+1 => do
    let w ← feed o r b q B z i
    let p := w.prod*r i
    let s := w.sum+b i
    let f ← advance o (1/w.prod^2) (1/p^2) s (s+B) (2*(i+1)+1) w.live
    return ⟨f,p,s,r i*w.base+q i⟩

theorem feed_spec {Q} (o : Ops Q) (r b q : Path) (B z : ℝ) {n D k}
    (a : Run (clockOf r) (total b) B n D k) :
    ∃ e, feed o r b q B z n = some ⟨e,gainAt r n,total b n,state r q 0 z n⟩ ∧
      picture o e = D ∧ e.pops = k := by
  induction a with
  | start =>
    refine ⟨⟨o.empty,0,0,0,0⟩,?_,?_,rfl⟩
    · simp [feed,gainAt,total,state]
    · simp [picture,openDeck,total,o.init]
  | @next i D E k j a step ih =>
    obtain ⟨e,hf,hp,hk⟩ := ih
    have hj := (run_cost (.next a step)).2.2.1
    obtain ⟨f,g,p,t⟩ := advance_spec o step (fuel := 2*(i+1)+1) (by omega) e hp
    refine ⟨f,?_,p,by rw [t,hk]⟩
    have eq₁ : gainAt r (i+1) = gainAt r i*r i := prod_range_succ r i
    have eq₂ : total b (i+1) = total b i+b i := sum_range_succ b i
    have eq₃ : state r q 0 z (i+1) = r i*state r q 0 z i+q i := by simp [state]
    simp only [clockOf,eq₁,eq₂] at g
    simp only [feed,hf,Option.bind_eq_bind,Option.bind,g,Option.pure_def,eq₁,eq₂,eq₃]

/-- All outputs coincide with the exact minima over every admissible n-step path.
At most 2m cells and 2m total complete removals through any prefix m. -/
theorem feed_minima {Q} (o : Ops Q) (r b q : Path) (B z : ℝ) (n : ℕ)
    (hr : ∀ i < n, 0 < r i ∧ r i < 1) (hb : ∀ i < n, 0 ≤ b i) (hB : 0 ≤ B) :
    ∀ m, 0 < m → m ≤ n → ∃ w, feed o r b q B z m = some w ∧
      (o.view w.live.data).length+w.live.pops = 2*m ∧
      (∃ η, Admissible r b B n η ∧ state r q η z m = w.out) ∧
      (∀ δ, Admissible r b B n δ → w.out ≤ state r q δ z m) := by
  intro m hm hn
  obtain ⟨D,k,h,a,t⟩ := all_ends r b q B z n hr hb hB
  obtain ⟨e,w,p,v⟩ := feed_spec o r b q B z (stream_run h m hn)
  obtain ⟨η,u,f,g⟩ := a m hm hn
  rw [← p] at f g
  have len := (t m hn).1
  rw [← p,← v] at len
  exact ⟨_,w,len,⟨η,u,f⟩,g⟩

theorem feed_global {Q} (o : Ops Q) (r b q : Path) (B z : ℝ) (n : ℕ) (hn : 0 < n)
    (hr : ∀ i < n, 0 < r i ∧ r i < 1) (hb : ∀ i < n, 0 ≤ b i) (hB : 0 ≤ B) :
    ∃ m ∈ Icc 1 n, ∃ w η, feed o r b q B z m = some w ∧
      Admissible r b B n η ∧ state r q η z m = w.out ∧
      ∀ j ∈ Icc 1 n, ∀ δ, Admissible r b B n δ → w.out ≤ state r q δ z j := by
  obtain ⟨D,k,h,a,_⟩ := all_ends r b q B z n hr hb hB
  obtain ⟨m,u,η,budget,e,f⟩ := stream_worst hn a
  obtain ⟨v,w,p,_⟩ := feed_spec o r b q B z (stream_run h m (mem_Icc.mp u).2)
  rw [← p] at e f
  exact ⟨m,u,_,η,w,budget,e,f⟩
#print axioms feed_spec
#print axioms feed_minima
#print axioms feed_global
end
end Periodic.Corridor
