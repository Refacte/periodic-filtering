import Endpoint
import Strip

/-! The dual slope is a query parameter. A witness at d may continue with slope d.
Only its ordinate and reward are stored. -/

open Finset Filter136.Taut
namespace Periodic.Corridor
noncomputable section
set_option maxHeartbeats 1600000

def prize (X Y : Path) (n : ℕ) := ∑ i ∈ range n, Real.sqrt (inc X i * inc Y i)

def gate (X S Y : Path) (B : ℝ) (n : ℕ) (d : ℝ) : Prop :=
  ∀ i, n = i+1 →
    (inc Y i / inc X i < d → Y n = S n+B) ∧
    (d < inc Y i / inc X i → Y n = S n)

structure Adjoin (X S Y : Path) (B : ℝ) (n : ℕ) (d : ℝ) : Prop where
  start : Y 0 = S 0
  lower : ∀ i ≤ n, S i ≤ Y i
  upper : ∀ i ≤ n, Y i ≤ S i+B
  forward : ∀ i < n, 0 ≤ inc Y i
  bends : contact (inc X) S Y B n
  exit : gate X S Y B n d

def Pin (X S : Path) (B : ℝ) (n : ℕ) (d y c : ℝ) : Prop :=
  ∃ Y, Adjoin X S Y B n d ∧ Y n = y ∧ prize X Y n = c

theorem pin_gate {X S : Path} {B d e y c : ℝ} {n : ℕ}
    (p : Pin X S B n d y c) (hi : d < e → y = S n+B) (lo : e < d → y = S n) :
    Pin X S B n e y c := by
  obtain ⟨Y,h,q,r⟩ := p
  refine ⟨Y,{ h with exit := ?_ },q,r⟩
  intro i hn
  obtain ⟨u,l⟩ := h.exit i hn
  constructor
  · intro t
    rcases lt_or_ge d e with g|g
    · exact q.trans (hi g)
    exact u (t.trans_le g)
  · intro t
    rcases lt_or_ge e d with g|g
    · exact q.trans (lo g)
    exact l (g.trans_lt t)

theorem pin_extend {X S : Path} {B d y c : ℝ} {n : ℕ}
    (p : Pin X S B n d y c) (g : 0 < inc X n) (hd : 0 ≤ d)
    (l : S (n+1) ≤ y + inc X n*d) (u : y + inc X n*d ≤ S (n+1)+B) :
    Pin X S B (n+1) d (y + inc X n*d) (c + inc X n*Real.sqrt d) := by
  obtain ⟨Y,h,hy,hc⟩ := p
  let Z : Path := fun i => if i ≤ n then Y i else y+inc X n*d
  have prev : ∀ i ≤ n, Z i = Y i := fun i hi => if_pos hi
  have last : Z (n+1) = y + inc X n*d := if_neg (by omega)
  have same (i) (hi : i < n) : inc Z i = inc Y i := by
    unfold inc
    rw [prev _ hi,prev _ hi.le]
  have v : inc Z n = inc X n*d := by
    rw [inc,last,prev _ le_rfl,hy,add_sub_cancel_left]
  have slope : inc Z n/inc X n = d := by rw [v]; field_simp
  refine ⟨Z,⟨(prev 0 (Nat.zero_le _)).trans h.start,?_,?_,?_,?_,?_⟩,last,?_⟩
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl|hh
    · exact last.symm ▸ l
    rw [prev _ (by omega)]
    exact h.lower i (by omega)
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl|hh
    · rw [last]; exact u
    rw [prev _ (by omega)]
    exact h.upper i (by omega)
  · intro i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with t|rfl
    · rw [same _ t]; exact h.forward i t
    rw [v]; exact mul_nonneg g.le hd
  · intro i hi
    rw [same i (by omega),prev (i+1) (by omega)]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with t|hh
    · rw [same _ t]
      exact h.bends i t
    rw [hh, slope]
    exact h.exit i hh.symm
  · intro i hi
    have hni : i = n := by omega
    rw [hni,slope]
    exact ⟨fun t => False.elim (lt_irrefl d t),fun t => False.elim (lt_irrefl d t)⟩
  · have a : prize X Z n = c := by
      rw [← hc]
      exact sum_congr rfl (fun i hi => by rw [same i (mem_range.mp hi)])
    unfold prize at a ⊢
    rw [sum_range_succ,a,v,← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq g.le]

def GoodCell (X S : Path) (B : ℝ) (n : ℕ) (p : Cell) : Prop :=
  p.x ≤ X n ∧ 0 ≤ p.a ∧ p.a ≤ p.b ∧
    ∀ d, p.a ≤ d → d ≤ p.b → Pin X S B n d (p.height (X n) d) (p.reward (X n) d)

theorem stable_good {X S : Path} {B : ℝ} {n : ℕ} (dx : 0 < inc X n) :
    Stable (X (n+1)) (GoodCell X S B n) := by
  constructor
  · intro p h
    exact ⟨h.1.trans_lt (sub_pos.mp dx),h.2.2.1⟩
  intro p h a b l k u
  exact ⟨h.1,h.2.1.trans l,k,fun d hd he => h.2.2.2 d (l.trans hd) (he.trans u)⟩

theorem good_grow {X S : Path} {B d : ℝ} {n : ℕ} {p : Cell}
    (dx : 0 < inc X n) (q : GoodCell X S B n p) (l : p.a ≤ d) (u : d ≤ p.b)
    (lo : S (n+1) ≤ p.height (X (n+1)) d)
    (up : p.height (X (n+1)) d ≤ S (n+1)+B) :
    Pin X S B (n+1) d (p.height (X (n+1)) d) (p.reward (X (n+1)) d) := by
  have a : p.height (X (n+1)) d = p.height (X n) d + inc X n*d := by
    unfold Cell.height inc; ring
  have b : p.reward (X (n+1)) d = p.reward (X n) d + inc X n*Real.sqrt d := by
    unfold Cell.reward inc; ring
  rw [a] at lo up ⊢
  rw [b]
  exact pin_extend (q.2.2.2 d l u) dx (q.2.1.trans l) lo up

theorem band_retime {X x : ℝ} {F : Cell → Prop} {A B : Mark} {u : List Cell}
    (a : Band X F u A B) :
    Band x F u ⟨A.d,A.h+(x-X)*A.d⟩ ⟨B.d,B.h+(x-X)*B.d⟩ := by
  induction a with
  | nil => exact .nil _
  | @cons p ps b hp _ ih =>
    have first : (⟨(p.first X).d,(p.first X).h+(x-X)*(p.first X).d⟩ : Mark) =
        p.first x := by
      simp only [Cell.first,Cell.height,Mark.mk.injEq]; constructor <;> first | trivial | ring
    have last : (⟨(p.last X).d,(p.last X).h+(x-X)*(p.last X).d⟩ : Mark) =
        p.last x := by
      simp only [Cell.last,Cell.height,Mark.mk.injEq]; constructor <;> first | trivial | ring
    rw [first]
    rw [last] at ih
    exact .cons hp ih

theorem band_grow {X S : Path} {B : ℝ} {n : ℕ} {A Z : Mark} {u : List Cell}
    (dx : 0 < inc X n) (h : Band (X (n+1)) (GoodCell X S B n) u A Z)
    (lo : S (n+1) ≤ A.h) (hi : Z.h ≤ S (n+1)+B) :
    Band (X (n+1)) (GoodCell X S B (n+1)) u A Z := by
  induction h with
  | nil => exact .nil _
  | @cons p ps b hp h ih =>
    have rise := (stable_good dx).rising p hp
    have ub := (band_value h (stable_good dx).rising).trans hi
    have mono (d e : ℝ) (k : d ≤ e) : p.height (X (n+1)) d ≤ p.height (X (n+1)) e :=
      add_le_add_right (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr rise.1.le)) _
    refine .cons ⟨rise.1.le,hp.2.1,rise.2,?_⟩ (ih (lo.trans (mono p.a p.b rise.2)) hi)
    intro d l r
    exact good_grow dx hp l r (lo.trans (mono _ _ l)) ((mono _ _ r).trans ub)
#print axioms pin_gate
#print axioms pin_extend
#print axioms stable_good
#print axioms good_grow
#print axioms band_retime
#print axioms band_grow
end
end Periodic.Corridor
