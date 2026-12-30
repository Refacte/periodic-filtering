import Strip

/-! A deterministic transition system over real records. The natural number in Step
counts complete removals across both sweeps. -/

open Filter136.Taut
namespace Periodic.Corridor
noncomputable section
set_option maxHeartbeats 1200000

theorem sweepL_single {x w : ℝ} {u v p k v' p' k'}
    (h : SweepL x w u v p k) (g : SweepL x w u v' p' k') :
    v = v' ∧ p = p' ∧ k = k' := by
  induction h generalizing v' p' k' with
  | take l =>
    cases g with
    | take => exact ⟨rfl,rfl,rfl⟩
    | pop r _ => exact False.elim (r.not_ge l)
  | pop l _ ih =>
    cases g with
    | take r => exact False.elim (l.not_ge r)
    | pop _ c =>
      obtain ⟨a,b,d⟩ := ih c
      exact ⟨a,b,congrArg Nat.succ d⟩

theorem sweepR_single {x w : ℝ} {u v p k v' p' k'}
    (h : SweepR x w u v p k) (g : SweepR x w u v' p' k') :
    v = v' ∧ p = p' ∧ k = k' := by
  have cancel (a b : List Cell) (p q : Cell) (e : a++[p] = b++[q]) :
      a = b ∧ p = q := by
    have he := congrArg List.reverse e
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.cons.injEq] at he
    exact ⟨by simpa using congrArg List.reverse he.2,he.1⟩
  induction h generalizing v' p' k' with
  | take l =>
    generalize ht : _ ++ [_] = u at g
    cases g with
    | take =>
      obtain ⟨rfl,rfl⟩ := cancel _ _ _ _ ht
      exact ⟨rfl,rfl,rfl⟩
    | pop r _ =>
      obtain ⟨rfl,rfl⟩ := cancel _ _ _ _ ht
      exact False.elim (r.not_ge l)
  | pop l _ ih =>
    generalize ht : _ ++ [_] = u at g
    cases g with
    | take r =>
      obtain ⟨rfl,rfl⟩ := cancel _ _ _ _ ht
      exact False.elim (l.not_ge r)
    | pop _ c =>
      obtain ⟨rfl,rfl⟩ := cancel _ _ _ _ ht
      obtain ⟨a,b,d⟩ := ih c
      exact ⟨a,b,congrArg Nat.succ d⟩

structure Deck where
  cells : List Cell
  cap : ℝ
  y : ℝ
  c : ℝ

def openDeck (y : ℝ) : Deck := ⟨[],0,y,0⟩
def stretch (D : Deck) (x t u : ℝ) : Cell :=
  ⟨D.cap,D.cap + (u-D.y)/(t-x),x,D.y,D.c⟩

def closeDeck (t l u : ℝ) (p q : Cell) (v : List Cell) : Deck :=
  ⟨⟨0,p.hit t l,t,l,p.reward t (p.hit t l)⟩ :: v,q.hit t u,u,q.reward t (q.hit t u)⟩

inductive Step (x t l u : ℝ) (D : Deck) : Deck → ℕ → Prop
| doStep {v z p q i j}
    (left : SweepL t l (D.cells ++ [stretch D x t u]) v p i)
    (right : SweepR t u v z q j) :
    Step x t l u D (closeDeck t l u p q z) (i+j)

theorem step_unique {x t l u : ℝ} {D F G k m}
    (a : Step x t l u D F k) (b : Step x t l u D G m) : F = G ∧ k = m := by
  cases a with
  | doStep a b' =>
    cases b with
    | doStep c d =>
      obtain ⟨rfl,rfl,rfl⟩ := sweepL_single a c
      obtain ⟨rfl,rfl,rfl⟩ := sweepR_single b' d
      exact ⟨rfl,rfl⟩

theorem step_length {x t l u : ℝ} {D F k} (a : Step x t l u D F k) :
    F.cells.length + k = D.cells.length + 2 := by
  cases a with
  | doStep g h =>
    have l := (sweepL_length g).1
    have r := (sweepR_length h).1
    simp only [List.length_append,List.length_cons,List.length_nil] at l
    simp only [closeDeck,List.length_cons]
    omega

inductive Run (X S : ℕ → ℝ) (B : ℝ) : ℕ → Deck → ℕ → Prop
| start : Run X S B 0 (openDeck (S 0)) 0
| next {n D E m k} (past : Run X S B n D m)
    (step : Step (X n) (X (n+1)) (S (n+1)) (S (n+1)+B) D E k) :
    Run X S B (n+1) E (m+k)

theorem run_unique {X S : ℕ → ℝ} {B n D E k m}
    (a : Run X S B n D k) (b : Run X S B n E m) : D = E ∧ k = m := by
  induction a generalizing E m with
  | start => cases b; exact ⟨rfl,rfl⟩
  | next _ s ih =>
    cases b with
    | next g h =>
      obtain ⟨rfl,rfl⟩ := ih g
      obtain ⟨rfl,rfl⟩ := step_unique s h
      exact ⟨rfl,rfl⟩

theorem run_cost {X S : ℕ → ℝ} {B n D k}
    (a : Run X S B n D k) :
    D.cells.length + k = 2*n ∧ D.cells.length ≤ 2*n ∧ k ≤ 2*n ∧ k+2*n ≤ 4*n := by
  induction a with
  | start => simp [openDeck]
  | next _ s ih =>
    have h := step_length s
    omega
#print axioms sweepL_single
#print axioms sweepR_single
#print axioms step_unique
#print axioms step_length
#print axioms run_unique
#print axioms run_cost
end
end Periodic.Corridor
