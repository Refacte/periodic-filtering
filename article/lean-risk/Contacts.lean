import Frame

namespace Periodic.Contacts
noncomputable section
open Grid Frame
set_option maxHeartbeats 1300000
variable {P : Physical.Cells} {N : ℕ} {D : ℝ} {x z : Path} {i : ℕ}

def Lawful (P : Physical.Cells) (N : ℕ) (x : Path) :=
  ∀ j < N, Laws (P j) (x j) (x (j+1))

theorem nonpositive (g : Stationary P N D x z) (hi : i ≤ N) (hz : z i < 0) :
    tap P N x i ≤ 0 := by
  by_contra! h
  have he := g.active i hi
  rw [Risk.loss,max_eq_right (by linarith),mul_zero] at he
  exact (mul_neg_of_pos_of_neg h hz).ne he

theorem goRight (g : Stationary P N D x z) (h : Lawful P N x)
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

theorem goLeft (g : Stationary P N D x z) (h : Lawful P N x)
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

theorem depressed (g : Stationary P N D x z) (h : Lawful P N x)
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

theorem top (g : Stationary P N D x z) (h : Lawful P N x)
    (hN : 1 ≤ N) (hi : i ≤ N) (hx : 0 ≤ x i) : z i = 0 :=
  le_antisymm (g.box i hi).2 (le_of_not_gt fun he =>
    (depressed g h hN hi he).not_ge hx)

theorem endpoints (g : Stationary P N D x z) (h : Lawful P N x)
    (hN : 1 ≤ N) : z 0 = 0 ∧ z N = 0 :=
  ⟨top g h hN (by omega) g.ends.1.ge,top g h hN le_rfl (g.ends.2 N le_rfl).ge⟩

theorem bothPos (g : Stationary P N D x z) (h : Lawful P N x) (hN : 1 ≤ N)
    (hp : 0 < i) (hn : i < N) (hz : z i < 0) (he : 2*z i < z (i-1) + z (i+1)) :
    0 < x (i-1) ∧ 0 < x (i+1) := by
  have hx := depressed g h hN hn.le hz
  have eq := g.balance i hp hn
  have l := h (i-1) (by omega)
  rw [Nat.sub_add_cancel hp] at l
  have r := h i hn
  have hr : A P x i ≤ 1/2 := r.lb.2
  have hl : B P x (i-1) ≤ 1/2 := (h _ (by omega)).rb.2
  constructor
  · by_contra! hy
    have e : B P x (i-1) = -1/2 := by
      unfold B
      rw [Nat.sub_add_cancel hp]
      exact (l.neg hy hx.le).2
    linarith
  · by_contra! hy
    have e : A P x i = -1/2 := (r.neg hx.le hy).1
    linarith

#print axioms nonpositive
#print axioms goRight
#print axioms goLeft
#print axioms depressed
#print axioms top
#print axioms endpoints
#print axioms bothPos
end
end Periodic.Contacts
