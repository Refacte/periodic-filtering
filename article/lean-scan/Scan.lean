import Deque
import Pin

/-! Extending a profile by one sample. The right flat extends as far as needed.
No initial guess of a maximum slope or knowledge of future samples is required. -/

open Finset Filter136.Taut
namespace Periodic.Corridor
noncomputable section
set_option maxHeartbeats 1700000

structure Ready (X S : Path) (B : ℝ) (n : ℕ) (D : Deck) : Prop where
  caps : 0 ≤ D.cap
  high : D.y ≤ S n + B
  top : 0 < n → D.y = S n + B
  body : Band (X n) (GoodCell X S B n) D.cells ⟨0,S n⟩ ⟨D.cap,D.y⟩
  right : ∀ d, D.cap ≤ d → Pin X S B n d D.y D.c

theorem ready_start {X S : Path} {B : ℝ} (hB : 0 ≤ B) :
    Ready X S B 0 (openDeck (S 0)) := by
  refine ⟨le_rfl,le_add_of_nonneg_right hB,fun h => (lt_irrefl 0 h).elim,.nil _,?_⟩
  intro d _
  refine ⟨S,⟨rfl,fun i _ => le_rfl,fun i _ => le_add_of_nonneg_right hB,
      fun i h => (Nat.not_lt_zero _ h).elim,fun i h => (Nat.not_lt_zero _ h).elim,
      fun i h => (Nat.succ_ne_zero _ h.symm).elim⟩,rfl,?_⟩
  simp [prize,openDeck]

theorem stretch_valid {X S : Path} {B : ℝ} {n D} (h : Ready X S B n D)
    (ht : 0 < inc X n) (hs : S n ≤ S (n+1)) :
    let p := stretch D (X n) (X (n+1)) (S (n+1)+B)
    GoodCell X S B n p ∧
    S (n+1)+B ≤ (p.last (X (n+1))).h := by
  have u : D.y ≤ S (n+1) + B := h.high.trans (by gcongr)
  have v : 0 < X (n+1) - X n := ht
  have z : 0 ≤ (S (n+1)+B-D.y)/(X (n+1)-X n) := div_nonneg (sub_nonneg.mpr u) ht.le
  refine ⟨⟨le_rfl,h.caps,le_add_of_nonneg_right z,?_⟩,?_⟩
  · intro d g _
    simpa [stretch,Cell.height,Cell.reward] using h.right d g
  · simp only [stretch,Cell.last,Cell.height,mul_add,mul_div_cancel₀ _ v.ne']
    linarith only [mul_nonneg v.le h.caps]

theorem new_strip {X S : Path} {B : ℝ} {n D} (h : Ready X S B n D)
    (ht : 0 < inc X n) (hs : S n ≤ S (n+1)) :
    let p := stretch D (X n) (X (n+1)) (S (n+1)+B)
    Band (X (n+1)) (GoodCell X S B n) (D.cells++[p]) ⟨0,S n⟩ (p.last (X (n+1))) := by
  have a := band_retime (x := X (n+1)) h.body
  simp only [mul_zero,add_zero] at a
  exact band_append a (.cons (stretch_valid h ht hs).1 (.nil _))

theorem pin_at_cut {X S : Path} {B w : ℝ} {n : ℕ} {p : Cell}
    (ht : 0 < inc X n)
    (hit : HitCell (X (n+1)) w (GoodCell X S B n) p)
    (lo : S (n+1) ≤ w) (up : w ≤ S (n+1)+B) :
    0 ≤ p.hit (X (n+1)) w ∧
    Pin X S B (n+1) (p.hit (X (n+1)) w) w (p.reward (X (n+1)) (p.hit (X (n+1)) w)) := by
  obtain ⟨g,l,r,hw⟩ := hit
  have a := good_grow ht g l r (lo.trans hw.ge) (hw.le.trans up)
  rw [hw] at a
  exact ⟨g.2.1.trans l,a⟩

theorem close_ready {X S : Path} {B : ℝ} {n : ℕ} {p q : Cell} {z : List Cell}
    (ht : 0 < inc X n) (hB : 0 ≤ B)
    (hp : HitCell (X (n+1)) (S (n+1)) (GoodCell X S B n) p)
    (hq : HitCell (X (n+1)) (S (n+1)+B) (GoodCell X S B n) q)
    (body : Band (X (n+1)) (GoodCell X S B n) z
      ⟨p.hit (X (n+1)) (S (n+1)),S (n+1)⟩ ⟨q.hit (X (n+1)) (S (n+1)+B),S (n+1)+B⟩) :
    Ready X S B (n+1) (closeDeck (X (n+1)) (S (n+1)) (S (n+1)+B) p q z) := by
  obtain ⟨pl,pp⟩ := pin_at_cut ht hp le_rfl (le_add_of_nonneg_right hB)
  obtain ⟨ql,qq⟩ := pin_at_cut ht hq (le_add_of_nonneg_right hB) le_rfl
  refine ⟨ql,le_rfl,fun _ => rfl,?_,?_⟩
  · let t := X (n+1)
    let w := S (n+1)
    let head : Cell := ⟨0,p.hit t w,t,w,p.reward t (p.hit t w)⟩
    have hf : GoodCell X S B (n+1) head := by
      refine ⟨le_rfl,le_rfl,pl,?_⟩
      intro d _ e
      have a := pin_gate (e := d) pp (fun k => (k.not_ge e).elim) (fun _ => rfl)
      simpa [head,t,w,Cell.height,Cell.reward] using a
    have first : head.first (X (n+1)) = ⟨0,w⟩ := by simp [head,t,Cell.first,Cell.height]
    have last : head.last (X (n+1)) = ⟨p.hit t w,w⟩ := by simp [head,t,Cell.last,Cell.height]
    have bg := band_grow ht body le_rfl le_rfl
    change Band _ _ (head::z) ⟨0,w⟩ _
    rw [← first]
    exact .cons hf (by rw [last]; exact bg)
  intro d e
  exact pin_gate qq (fun _ => rfl) (fun k => (k.not_ge e).elim)

theorem step_total {X S : Path} {B : ℝ} {n : ℕ} {D : Deck}
    (h : Ready X S B n D) (hB : 0 ≤ B) (ht : 0 < inc X n) (hs : S n ≤ S (n+1)) :
    ∃ E k, Step (X n) (X (n+1)) (S (n+1)) (S (n+1)+B) D E k ∧ Ready X S B (n+1) E := by
  have stable : Stable (X (n+1)) (GoodCell X S B n) := stable_good ht
  have upper := (stretch_valid h ht hs).2
  obtain ⟨v,p,i,a,b,c⟩ := sweepL_total (w := S (n+1)) stable
    (new_strip h ht hs) (by simp) hs ((le_add_of_nonneg_right hB).trans upper)
  obtain ⟨z,q,j,f,g,m⟩ := sweepR_total stable c (sweepL_length a).2
    (le_add_of_nonneg_right hB) upper
  exact ⟨_,_,.doStep a f,close_ready ht hB b g m⟩

theorem run_total {X S : Path} {B : ℝ} {n : ℕ} (hB : 0 ≤ B)
    (ht : ∀ i < n, 0 < inc X i) (hs : ∀ i < n, S i ≤ S (i+1)) :
    ∃ D k, Run X S B n D k ∧ Ready X S B n D := by
  induction n with
  | zero => exact ⟨_,_,.start,ready_start hB⟩
  | succ n ih =>
    obtain ⟨D,k,r,h⟩ := ih (fun i hi => ht _ (by omega)) (fun i hi => hs _ (by omega))
    obtain ⟨E,j,s,v⟩ := step_total h hB (ht n (by omega)) (hs n (by omega))
    exact ⟨_,_,.next r s,v⟩

theorem run_correct {X S : Path} {B : ℝ} {n : ℕ} {D k}
    (hB : 0 ≤ B) (ht : ∀ i < n, 0 < inc X i) (hs : ∀ i < n, S i ≤ S (i+1))
    (r : Run X S B n D k) (hn : 0 < n) :
    ∃ Y, Polygon (inc X) S B n Y ∧ prize X Y n = D.c := by
  obtain ⟨E,j,a,h⟩ := run_total hB ht hs
  obtain ⟨rfl,rfl⟩ := run_unique a r
  obtain ⟨Y,p,y,c⟩ := h.right _ le_rfl
  exact ⟨Y,⟨p.start,y.trans (h.top hn),p.lower,p.upper,p.forward,p.bends⟩,c⟩
#print axioms ready_start
#print axioms stretch_valid
#print axioms new_strip
#print axioms pin_at_cut
#print axioms close_ready
#print axioms step_total
#print axioms run_total
#print axioms run_correct
end
end Periodic.Corridor
