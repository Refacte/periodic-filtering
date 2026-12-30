import Ends

/-! The real-deque algorithm in functional form. The mathematical view is
used only by the proofs. No traversal to obtain a length, no reversal and
no call to view occur in the algorithm. -/

open Filter136.Taut
namespace Periodic.Corridor
noncomputable section
set_option maxHeartbeats 1700000

structure Ops (Q : Type) where
  empty : Q
  pushL : Cell → Q → Q
  pushR : Cell → Q → Q
  popL : Q → Cell × Q
  popR : Q → Cell × Q
  view : Q → List Cell
  init : view empty = []
  pl : ∀ p t, view (pushL p t) = p :: view t
  pr : ∀ p t, view (pushR p t) = view t ++ [p]
  left : ∀ t p ps, view t = p :: ps → (popL t).1 = p ∧ view (popL t).2 = ps
  right : ∀ t p ps, view t = ps ++ [p] → (popR t).1 = p ∧ view (popR t).2 = ps

/-- An instance for consistency of the interface. Its right end is slow.
Operation counts below use deque primitives, not this representation. -/
def listModel : Ops (List Cell) where
  empty := []
  pushL := List.cons
  pushR := fun p t => t ++ [p]
  popL := fun t => match t with
    | [] => (⟨0,0,0,0,0⟩,[])
    | p::ps => (p,ps)
  popR := fun t => match t.reverse with
    | [] => (⟨0,0,0,0,0⟩,[])
    | p::ps => (p,ps.reverse)
  view := id
  init := rfl
  pl := fun _ _ => rfl
  pr := fun _ _ => rfl
  left := by intro t p ps h; change t = p::ps at h; subst t; exact ⟨rfl,rfl⟩
  right := by intro t p ps h; change t = ps ++ [p] at h; subst t; simp

structure Result (Q : Type) where
  data : Q
  slope : ℝ
  score : ℝ
  drops : ℕ

def hitL {Q} (o : Ops Q) (x w : ℝ) : ℕ → Q → ℕ → Option (Result Q)
  | 0, _, _ => none
  | fuel+1, t, k =>
    let p := o.popL t
    if w ≤ p.1.height x p.1.b then
      let d := p.1.hit x w
      some ⟨o.pushL {p.1 with a := d} p.2,d,p.1.reward x d,k⟩
    else hitL o x w fuel p.2 (k+1)

def hitR {Q} (o : Ops Q) (x w : ℝ) : ℕ → Q → ℕ → Option (Result Q)
  | 0, _, _ => none
  | fuel+1, t, k =>
    let p := o.popR t
    if p.1.height x p.1.a ≤ w then
      let d := p.1.hit x w
      some ⟨o.pushR {p.1 with b := d} p.2,d,p.1.reward x d,k⟩
    else hitR o x w fuel p.2 (k+1)

def Reflects {Q} (o : Ops Q) (x w : ℝ) (r : Result Q) (v : List Cell) (p : Cell) (k : ℕ) :=
  o.view r.data = v ∧ r.slope = p.hit x w ∧ r.score = p.reward x (p.hit x w) ∧ r.drops = k

theorem hitL_spec {Q} (o : Ops Q) {x w u v p k}
    (h : SweepL x w u v p k) {t fuel} (i : ℕ)
    (ht : o.view t = u) (hi : k < fuel) :
    ∃ r, hitL o x w fuel t i = some r ∧ Reflects o x w r v p (i+k) := by
  induction h generalizing t i fuel with
  | @take p ps l =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨e,f⟩ := o.left _ _ _ ht
      change w ≤ p.height x p.b at l
      rw [hitL]
      simp only [e,if_pos l]
      exact ⟨_,rfl,by simp [Reflects,o.pl,f]⟩
  | @pop p ps qs q k l _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨e,f⟩ := o.left _ _ _ ht
      change p.height x p.b < w at l
      rw [hitL]
      simp only [e,if_neg l.not_ge]
      rw [show i+(k+1)=i+1+k by omega]
      exact ih _ f (by omega)

theorem hitR_spec {Q} (o : Ops Q) {x w u v p k}
    (h : SweepR x w u v p k) {t fuel} (i : ℕ)
    (ht : o.view t = u) (hi : k < fuel) :
    ∃ r, hitR o x w fuel t i = some r ∧ Reflects o x w r v p (i+k) := by
  induction h generalizing t i fuel with
  | @take p ps l =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨e,f⟩ := o.right _ _ _ ht
      change p.height x p.a ≤ w at l
      rw [hitR]
      simp only [e,if_pos l]
      exact ⟨_,rfl,by simp [Reflects,o.pr,f]⟩
  | @pop p ps qs q k l _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨e,f⟩ := o.right _ _ _ ht
      change w < p.height x p.a at l
      rw [hitR]
      simp only [e,if_neg l.not_ge]
      rw [show i+(k+1)=i+1+k by omega]
      exact ih _ f (by omega)

structure Live (Q : Type) where
  data : Q
  cap : ℝ
  top : ℝ
  score : ℝ
  pops : ℕ

def picture {Q} (o : Ops Q) (u : Live Q) : Deck := ⟨o.view u.data,u.cap,u.top,u.score⟩

def advance {Q} (o : Ops Q) (x t l u : ℝ) (fuel : ℕ) (e : Live Q) : Option (Live Q) := do
  let r := e.cap + (u-e.top)/(t-x)
  let v ← hitL o t l fuel (o.pushR ⟨e.cap,r,x,e.top,e.score⟩ e.data) e.pops
  let z ← hitR o t u fuel v.data v.drops
  return ⟨o.pushL ⟨0,v.slope,t,l,v.score⟩ z.data,z.slope,u,z.score,z.drops⟩

theorem advance_spec {Q} (o : Ops Q) {x t l u D E k fuel}
    (a : Step x t l u D E k) (h : k < fuel) (e : Live Q) (g : picture o e = D) :
    ∃ f, advance o x t l u fuel e = some f ∧ picture o f = E ∧ f.pops = e.pops+k := by
  subst D
  cases a with
  | @doStep v z p q i j ll rr =>
    obtain ⟨L,hl,vl,al,cl,kl⟩ := hitL_spec o ll e.pops
      (o.pr (stretch (picture o e) x t u) e.data) (fuel := fuel) (by omega)
    obtain ⟨R,hr,vr,ar,cr,kr⟩ := hitR_spec o rr L.drops vl (fuel := fuel) (by omega)
    simp only [picture,stretch] at hl
    unfold advance
    simp only [hl,hr,Option.bind_eq_bind,Option.bind,Option.pure_def]
    refine ⟨_,rfl,?_,?_⟩
    · simp [picture,closeDeck,o.pl,vr,al,cl,ar,cr]
    · simp only [kr,kl,Nat.add_assoc]
#print axioms hitL_spec
#print axioms hitR_spec
#print axioms advance_spec
end
end Periodic.Corridor
