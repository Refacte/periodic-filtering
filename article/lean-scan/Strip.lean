import Corridor

/-! A slope-space deque. Each cell stores the last contact and the reward there.
The list is a mathematical model of a deque, accessed only at its ends. -/

open Filter136.Taut
namespace Periodic.Corridor
noncomputable section
set_option maxHeartbeats 1100000

structure Cell where
  a : ℝ
  b : ℝ
  x : ℝ
  y : ℝ
  c : ℝ

def Cell.height (p : Cell) (X d : ℝ) := p.y + (X-p.x)*d
def Cell.reward (p : Cell) (X d : ℝ) := p.c + (X-p.x)*Real.sqrt d
def Cell.hit (p : Cell) (X w : ℝ) := (w-p.y)/(X-p.x)

structure Mark where
  d : ℝ
  h : ℝ

def Cell.first (p : Cell) (X : ℝ) : Mark := ⟨p.a,p.height X p.a⟩
def Cell.last (p : Cell) (X : ℝ) : Mark := ⟨p.b,p.height X p.b⟩

inductive Band (X : ℝ) (F : Cell → Prop) : List Cell → Mark → Mark → Prop
| nil (a) : Band X F [] a a
| cons {p : Cell} {ps : List Cell} {b : Mark} (hp : F p)
    (hs : Band X F ps (p.last X) b) : Band X F (p::ps) (p.first X) b

def RisingCell (X : ℝ) (p : Cell) : Prop := p.x < X ∧ p.a ≤ p.b

theorem band_append {X : ℝ} {F : Cell → Prop} {A B C : Mark} {u v : List Cell}
    (a : Band X F u A B) (b : Band X F v B C) : Band X F (u++v) A C := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

theorem band_last {X : ℝ} {F : Cell → Prop} {A B : Mark} {u : List Cell}
    (a : Band X F u A B) (hu : u ≠ []) :
    ∃ v p, u = v ++ [p] ∧ F p ∧ B = p.last X ∧ Band X F v A (p.first X) := by
  induction a with
  | nil => contradiction
  | @cons p ps b hp hs ih =>
    by_cases hh : ps = []
    · subst ps
      cases hs
      exact ⟨[],p,rfl,hp,rfl,.nil _⟩
    obtain ⟨v,q,hv,hq,hb,ht⟩ := ih hh
    exact ⟨p::v,q,by rw [hv]; rfl,hq,hb,.cons hp ht⟩

theorem band_value {X : ℝ} {F : Cell → Prop} {A B : Mark} {u : List Cell}
    (a : Band X F u A B) (up : ∀ p, F p → RisingCell X p) : A.h ≤ B.h := by
  induction a with
  | nil => exact le_rfl
  | @cons p ps b hp _ ih =>
    obtain ⟨g,k⟩ := up p hp
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr g.le)) _) ih

theorem slice {p : Cell} {X w : ℝ} (h : p.x < X)
    (l : (p.first X).h ≤ w) (r : w ≤ (p.last X).h) :
    p.a ≤ p.hit X w ∧ p.hit X w ≤ p.b ∧ p.height X (p.hit X w) = w := by
  change p.y + (X-p.x)*p.a ≤ w at l
  change w ≤ p.y + (X-p.x)*p.b at r
  have g : 0 < X-p.x := sub_pos.mpr h
  unfold Cell.hit Cell.height
  exact ⟨(le_div_iff₀ g).mpr (by linarith),
    (div_le_iff₀ g).mpr (by linarith),by field_simp; ring⟩

/-- Pop left endpoints strictly below the requested level, then solve once.
The cost index counts only complete cell removals. -/
inductive SweepL (X w : ℝ) : List Cell → List Cell → Cell → ℕ → Prop
| take {p : Cell} {ps} (h : w ≤ (p.last X).h) :
    SweepL X w (p::ps) ({p with a := p.hit X w}::ps) p 0
| pop {p : Cell} {ps qs q k} (h : (p.last X).h < w)
    (s : SweepL X w ps qs q k) : SweepL X w (p::ps) qs q (k+1)

inductive SweepR (X w : ℝ) : List Cell → List Cell → Cell → ℕ → Prop
| take {p : Cell} {ps} (h : (p.first X).h ≤ w) :
    SweepR X w (ps++[p]) (ps++[{p with b := p.hit X w}]) p 0
| pop {p : Cell} {ps qs q k} (h : w < (p.first X).h)
    (s : SweepR X w ps qs q k) : SweepR X w (ps++[p]) qs q (k+1)

theorem sweepL_length {X w : ℝ} {u v p k} (s : SweepL X w u v p k) :
    v.length+k = u.length ∧ v ≠ [] := by
  induction s with
  | take => simp
  | pop _ _ ih => exact ⟨by simp [← Nat.add_assoc,ih.1],ih.2⟩

theorem sweepR_length {X w : ℝ} {u v p k} (s : SweepR X w u v p k) :
    v.length+k = u.length ∧ v ≠ [] := by
  induction s with
  | take => simp
  | pop _ _ ih => exact ⟨by simp [← Nat.add_assoc,ih.1],ih.2⟩

/-- A cell invariant stable under restriction of its slope interval. -/
structure Stable (X : ℝ) (F : Cell → Prop) : Prop where
  rising : ∀ p, F p → RisingCell X p
  sub : ∀ p, F p → ∀ a b, p.a ≤ a → a ≤ b → b ≤ p.b → F {p with a := a, b := b}

def HitCell (X w : ℝ) (F : Cell → Prop) (p : Cell) : Prop :=
  F p ∧ p.a ≤ p.hit X w ∧ p.hit X w ≤ p.b ∧ p.height X (p.hit X w) = w

theorem sweepL_total {X w : ℝ} {F : Cell → Prop} {A B : Mark} {u : List Cell}
    (s : Stable X F) (a : Band X F u A B) (hu : u ≠ []) (l : A.h ≤ w) (r : w ≤ B.h) :
    ∃ v p k, SweepL X w u v p k ∧ HitCell X w F p ∧
      Band X F v ⟨p.hit X w,w⟩ B := by
  induction a with
  | nil => contradiction
  | @cons p ps b hp hs ih =>
    by_cases h : w ≤ (p.last X).h
    · obtain ⟨ha,hb,hw⟩ := slice (s.rising p hp).1 l h
      refine ⟨_,_,_,.take h,⟨hp,ha,hb,hw⟩,?_⟩
      have e : (⟨p.hit X w,w⟩ : Mark) = ({p with a := p.hit X w} : Cell).first X :=
        congrArg (fun y => Mark.mk (p.hit X w) y) hw.symm
      rw [e]
      exact .cons (s.sub p hp _ _ ha hb le_rfl) hs
    have ne : ps ≠ [] := by intro hh; subst ps; cases hs; contradiction
    obtain ⟨v,q,k,c,d,t⟩ := ih ne (le_of_not_ge h) r
    exact ⟨v,q,k+1,.pop (lt_of_not_ge h) c,d,t⟩

theorem sweepR_total {X w : ℝ} {F : Cell → Prop} {A B : Mark} {u : List Cell}
    (s : Stable X F) (a : Band X F u A B) (hu : u ≠ []) (l : A.h ≤ w) (r : w ≤ B.h) :
    ∃ v p k, SweepR X w u v p k ∧ HitCell X w F p ∧
      Band X F v A ⟨p.hit X w,w⟩ := by
  suffices aux : ∀ n : ℕ, ∀ (z : List Cell) (t : Mark), z.length ≤ n →
      Band X F z A t → z ≠ [] → w ≤ t.h →
      ∃ v p k, SweepR X w z v p k ∧ HitCell X w F p ∧
        Band X F v A ⟨p.hit X w,w⟩ from aux _ u B le_rfl a hu r
  intro n
  induction n with
  | zero => intro z t hz _ ne; exact False.elim (ne (by simpa using hz))
  | succ n ih =>
    intro z t hz hh ne ht
    obtain ⟨u,p,rfl,hp,rfl,hb⟩ := band_last hh ne
    by_cases h : (p.first X).h ≤ w
    · obtain ⟨ha,hc,hw⟩ := slice (s.rising p hp).1 h ht
      refine ⟨_,_,_,.take h,⟨hp,ha,hc,hw⟩,?_⟩
      have e : (⟨p.hit X w,w⟩ : Mark) = ({p with b := p.hit X w} : Cell).last X :=
        congrArg (fun y => Mark.mk (p.hit X w) y) hw.symm
      rw [e]
      exact band_append hb (.cons (s.sub p hp _ _ le_rfl ha hc) (.nil _))
    have nn : u ≠ [] := by
      intro he
      subst u
      cases hb
      exact h l
    obtain ⟨v,q,k,c,d,g⟩ := ih u _ (by simpa using hz) hb nn (le_of_not_ge h)
    exact ⟨v,q,k+1,.pop (lt_of_not_ge h) c,d,g⟩
#print axioms band_append
#print axioms band_last
#print axioms band_value
#print axioms slice
#print axioms sweepL_length
#print axioms sweepR_length
#print axioms sweepL_total
#print axioms sweepR_total
end
end Periodic.Corridor
