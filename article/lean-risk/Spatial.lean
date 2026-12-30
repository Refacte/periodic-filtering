import Weighted
import Dual

namespace Periodic.Spatial
noncomputable section
open Grid Frame Contacts
set_option maxHeartbeats 1300000
variable {P : Physical.Cells} {N : ℕ} {D : Path} {x z : Path} {i : ℕ}

theorem nonpositive (g : Weighted.Pair P N D x z) (hi : i ≤ N) (hz : z i < 0) :
    tap P N x i ≤ 0 := by
  by_contra! h
  have he := g.active i hi
  exact (mul_neg_of_pos_of_neg h hz).not_ge (by rw [he]; exact (Risk.loss_bounds _).1 : 0 ≤ tap P N x i * z i)

theorem goRight (g : Weighted.Pair P N D x z) (h : Lawful P N x)
    (hi : i < N) (hz : z i < 0) (hx : 0 ≤ x i)
    (hf : Physical.L (P i) + x i - x (i+1) ≤ 0) : False := by
  have hu : i ≤ N := hi.le
  induction hu using Nat.decreasingInduction with
  | self => omega
  | of_succ i hi' ih =>
    obtain ⟨hy,hr⟩ := (h i (by omega)).forward hx hf
    by_cases hv' : N ≤ i+1
    · exact hy.ne' (g.ends.2 _ hv')
    have hi : i+1 < N := by omega
    have he := g.balance (i+1) (by omega) hi
    rw [Nat.add_sub_cancel] at he
    change B P x i = _ at hr
    have hb : -1/2 ≤ A P x (i+1) := (h _ hi).lb.1
    have hv := (g.box (i+1+1) (by omega)).2
    have hn : z (i+1) < 0 := by linarith
    have ht := nonpositive g hi.le hn
    rw [tap,if_pos hi,if_pos (by omega : 0 < i+1),Nat.add_sub_cancel] at ht
    exact ih hi hn hy.le (by linarith only [ht,hf,(h i (by omega)).positiveL,(h i (by omega)).positiveR])

theorem goLeft (g : Weighted.Pair P N D x z) (h : Lawful P N x)
    (hi : i ≤ N) (hp : 0 < i) (hz : z i < 0) (hx : 0 ≤ x i)
    (hf : Physical.R (P (i-1)) + x i - x (i-1) ≤ 0) : False := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Nat.add_sub_cancel] at hf
    have hc := h i (by omega)
    obtain ⟨hy,hr⟩ := hc.backward hx hf
    by_cases he : i = 0
    · subst i
      exact hy.ne' g.ends.1
    have eq := g.balance i (by omega) (by omega)
    change A P x i = _ at hr
    have hb : -1/2 ≤ B P x (i-1) := (h _ (by omega)).rb.1
    have hv := (g.box (i-1) (by omega)).2
    have hn : z i < 0 := by linarith
    have ht := nonpositive g (by omega) hn
    rw [tap,if_pos (by omega : i < N),if_pos (by omega : 0 < i)] at ht
    exact ih (by omega) (by omega) hn hy.le (by linarith only [ht,hf,hc.positiveL,hc.positiveR])

theorem depressed (g : Weighted.Pair P N D x z) (h : Lawful P N x)
    (hN : 1 ≤ N) (hi : i ≤ N) (hz : z i < 0) : x i < 0 := by
  by_contra! hx
  have ht := nonpositive g hi hz
  unfold tap at ht
  by_cases hp : 0 < i
  · rw [if_pos hp] at ht
    by_cases hn : i < N
    · rw [if_pos hn] at ht
      by_cases hf : Physical.L (P i) + x i - x (i+1) ≤ 0
      · exact goRight g h hn hz hx hf
      · exact goLeft g h hi hp hz hx (by linarith)
    · rw [if_neg hn,zero_add] at ht
      exact goLeft g h hi hp hz hx ht
  · rw [if_neg hp,add_zero,if_pos (by omega : i < N)] at ht
    exact goRight g h (by omega) hz hx ht

theorem top (g : Weighted.Pair P N D x z) (h : Lawful P N x)
    (hN : 1 ≤ N) (hi : i ≤ N) (hx : 0 ≤ x i) : z i = 0 :=
  le_antisymm (g.box i hi).2 (le_of_not_gt fun he =>
    (depressed g h hN hi he).not_ge hx)

theorem endpoints (g : Weighted.Pair P N D x z) (h : Lawful P N x)
    (hN : 1 ≤ N) : z 0 = 0 ∧ z N = 0 :=
  ⟨top g h hN (by omega) g.ends.1.ge,top g h hN le_rfl (g.ends.2 N le_rfl).ge⟩

theorem before (g : Weighted.Pair P N D x z) (h : Lawful P N x)
    (hN : 1 ≤ N) (hc : ∀ i, D i ≤ 0.0000003) : z (N-1) = 0 := by
  apply le_antisymm (g.box _ (by omega : N-1 ≤ N)).2
  by_contra! hz
  have ht := top g h hN (show 0 ≤ N by omega) g.ends.1.ge
  by_cases hn : N = 1
  · subst N
    exact hz.ne ht
  have hx := depressed g h hN (by omega : N-1 ≤ N) hz
  have hb := g.balance (N-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel hN,(endpoints g h hN).2] at hb
  have ha : A P x (N-1) = -1/2 :=
    ((h (N-1) (by omega)).neg hx.le (g.ends.2 _ (by omega)).le).1
  have hu : B P x (N-1-1) ≤ 1/2 := (h _ (by omega : N-1-1 < N)).rb.2
  have hz' : z (N-1-1) < 0 := by linarith
  have hy := depressed g h hN (by omega : N-1-1 ≤ N) hz'
  have hh : B P x (N-1-1) = -1/2 :=
    ((h (N-1-1) (by omega)).neg hy.le (by rw [show N-1-1+1=N-1 by omega]; exact hx.le)).2
  have hv := (g.box (N-1-1) (by omega)).1
  linarith [hc (N-1-1)]

open Dual Finset MeasureTheory
theorem joins (hp : ∀ i < N, Continuous (P i))
    (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t) (g : Weighted.Pair P N D x z) :
    Weak.joins N (witness P x z) z (slope P x z) := by
  intro i hi
  obtain ⟨hd,hl,h0,h1,d0,d1,_⟩ := Primal.piece (hp i hi) (hq i hi)
    (x i) (x (i+1)) (z i) (z (i+1))
  refine ⟨hd,hl,h0,h1,d0.trans ?_,d1.trans ?_⟩
  · by_cases he : i = 0
    · subst i; rfl
    rw [Dual.slope,if_neg he]
    change z (i+1)-z i-A P x i = _
    linarith only [g.balance i (by omega) hi]
  · rw [Dual.slope,if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel]
    rfl

theorem equality (hp : ∀ i < N, Continuous (P i))
    (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t) (g : Weighted.Pair P N D x z) :
    Weak.value P (witness P x z) N = Weighted.price P N D x := by
  rw [Weak.identity hp (joins hp hq g) g.ends,Weighted.price,smooth]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    obtain ⟨_,_,_,_,_,_,he⟩ := Primal.piece (hp i h) (hq i h)
      (x i) (x (i+1)) (z i) (z (i+1))
    unfold Physical.cost Physical.error witness
    apply intervalIntegral.integral_congr_ae_restrict
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [he] with t ht
    rw [ht,sg]
    split
    · rename_i ht'
      rw [neg_one_mul,abs_of_neg ht']
    · rename_i ht'
      rw [one_mul,abs_of_nonneg (le_of_not_gt ht')]
  · exact sum_congr rfl fun i hi => g.active i (Nat.le_of_lt_succ (mem_range.mp hi))


#print axioms nonpositive
#print axioms goRight
#print axioms goLeft
#print axioms depressed
#print axioms top
#print axioms endpoints
#print axioms before
#print axioms joins
#print axioms equality
end
end Periodic.Spatial

