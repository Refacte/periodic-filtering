import Contacts

namespace Periodic.Isolate
noncomputable section
open Grid Frame Contacts
set_option maxHeartbeats 1200000
variable {P : Physical.Cells} {N : ℕ} {D : ℝ} {x z : Path} {i : ℕ}

theorem noDown (g : Stationary P N D x z) (h : Lawful P N x) (hN : 1 ≤ N)
    (hi : i ≤ N) (hp : 0 < i) (hy : z (i-1) < 0) (he : z i ≤ z (i-1)) : False := by
  induction hi using Nat.decreasingInduction with
  | self => linarith only [(endpoints g h hN).2,hy,he]
  | of_succ i hi ih =>
    have hz := he.trans_lt hy
    have hv : z (i-1) + z (i+1) ≤ 2*z i := by
      by_contra! h'
      exact (bothPos g h hN hp hi hz h').1.not_ge (depressed g h hN (by omega) hy).le
    exact ih (by omega) (by simpa using hz) (by rw [Nat.add_sub_cancel];linarith)

theorem noUp (g : Stationary P N D x z) (h : Lawful P N x) (hN : 1 ≤ N)
    (hi : i < N) (hy : z (i+1) < 0) (he : z i ≤ z (i+1)) : False := by
  induction i with
  | zero => linarith only [(endpoints g h hN).1,hy,he]
  | succ i ih =>
    have hz := he.trans_lt hy
    have hv : z i + z (i+1+1) ≤ 2*z (i+1) := by
      by_contra! h'
      exact (bothPos g h hN (by omega) hi hz (by simpa using h')).2.not_ge
        (depressed g h hN (by omega) hy).le
    exact ih (by omega) hz (by linarith)

theorem apart (g : Stationary P N D x z) (h : Lawful P N x) (hN : 1 ≤ N)
    (hi : i < N) : z i = 0 ∨ z (i+1) = 0 := by
  by_contra! he
  have h₁ := lt_of_le_of_ne (g.box i hi.le).2 he.1
  have h₂ := lt_of_le_of_ne (g.box (i+1) hi).2 he.2
  rcases le_total (z i) (z (i+1)) with h'|h'
  · exact noUp g h hN hi h₂ h'
  · exact noDown (i:=i+1) g h hN hi (by omega) (by simpa using h₁) (by simpa using h')

theorem isolate (g : Stationary P N D x z) (h : Lawful P N x) (hN : 1 ≤ N)
    (hi : i ≤ N) (hz : z i < 0) :
    2 ≤ i ∧ i+2 ≤ N ∧ z (i-1) = 0 ∧ z (i+1) = 0 ∧
    0 < x (i-1) ∧ 0 < x (i+1) := by
  have h₀ := (endpoints g h hN).1
  have h₁ := (endpoints g h hN).2
  have hp : 0 < i := Nat.pos_of_ne_zero fun e => hz.ne (e ▸ h₀)
  have hn : i < N := lt_of_le_of_ne hi fun e => hz.ne (e ▸ h₁)
  have hr := (apart g h hN hn).resolve_left hz.ne
  have ht := apart g h hN (show i-1 < N by omega)
  rw [Nat.sub_add_cancel hp] at ht
  have hl := ht.resolve_right hz.ne
  obtain ⟨pl,pr⟩ := bothPos g h hN hp hn hz (by linarith)
  have ht₁ : i-1 ≠ 0 := fun e => pl.ne' (by rw [e,g.ends.1])
  have ht₂ : ¬ N ≤ i+1 := fun e => pr.ne' (g.ends.2 _ e)
  exact ⟨by omega,by omega,hl,hr,pl,pr⟩

theorem arcs (g : Stationary P N D x z) (h : Lawful P N x) (hN : 1 ≤ N)
    (hi : i ≤ N) (hz : z i < 0) :
    ∃ a ∈ Set.Ioo (0:ℝ) 1, ∃ b ∈ Set.Ioo (0:ℝ) 1,
      2 * (-z i) = a^2 + b^2 - 1 ∧ -z i < (1-a)^2 ∧ -z i < (1-b)^2 := by
  obtain ⟨m,n,yl,yr,pl,pr⟩ := isolate g h hN hi hz
  have hx := depressed g h hN hi hz
  have hl := h (i-1) (by omega)
  have hh : i-1+1 = i := by omega
  rw [hh] at hl
  obtain ⟨a,ha,e₁,e₂⟩ := hl.lr pl hx
  obtain ⟨b,hb,e₃,e₄⟩ := (h i (by omega)).rl hx pr
  have al : A P x (i-1) = 1/2 - (1-a)^2 := by unfold A; rw [hh];exact e₁
  have bl : B P x (i-1) = -1/2 + a^2 := by unfold B;rw [hh];exact e₂
  have ar : A P x i = -1/2 + b^2 := e₃
  have br : B P x i = 1/2 - (1-b)^2 := e₄
  have q₁ : -1/2 < B P x (i-1-1) := (h _ (by omega)).posR (by rwa [show i-1-1+1=i-1 by omega])
  have q₂ : -1/2 < A P x (i+1) := (h _ (by omega)).posL pr
  have eq₁ := g.balance (i-1) (by omega) (by omega)
  have eq₂ := g.balance (i+1) (by omega) (by omega)
  rw [hh] at eq₁
  rw [Nat.add_sub_cancel] at eq₂
  exact ⟨a,ha,b,hb,by linarith only [g.balance i (by omega) (by omega),bl,ar,yl,yr],
    by linarith only [eq₁,q₁,al,yl,(g.box (i-1-1) (by omega)).2],
    by linarith only [eq₂,q₂,br,yr,(g.box (i+1+1) (by omega)).2]⟩

theorem strict (g : Stationary P N D x z) (h : Lawful P N x) (hN : 1 ≤ N)
    (hi : i ≤ N) : -(1/16:ℝ) < z i := by
  by_contra! h'
  obtain ⟨a,ha,b,hb,eq,h₁,h₂⟩ := arcs g h hN hi (by linarith)
  have test (a : ℝ) (h : a < 1) (v : -z i < (1-a)^2) : a < 3/4 := by
    by_contra! hm
    have hv := pow_le_pow_left₀ (sub_nonneg.mpr h.le) (show 1-a ≤ 1/4 by linarith) 2
    linarith
  have hl := pow_lt_pow_left₀ (test a ha.2 h₁) ha.1.le (by decide : (2:ℕ) ≠ 0)
  have hr := pow_lt_pow_left₀ (test b hb.2 h₂) hb.1.le (by decide : (2:ℕ) ≠ 0)
  linarith

theorem retarget (g : Stationary P N D x z) (h : Lawful P N x) (hN : 1 ≤ N)
    {d : ℝ} (hd : min D (1/16) ≤ d) (hu : d ≤ D) : Stationary P N d x z := by
  refine ⟨g.ends,fun i hi => ⟨?_,(g.box i hi).2⟩,?_,g.balance⟩
  · have h' := strict g h hN hi
    have hb := (g.box i hi).1
    rcases le_total D (1/16:ℝ) with hr|hr
    · rw [min_eq_left hr] at hd;linarith
    · rw [min_eq_right hr] at hd;linarith
  · intro i hi
    rw [g.active i hi]
    rcases hu.eq_or_lt with he|he
    · rw [he]
    have hl : (1/16:ℝ) ≤ d := by
      rcases le_total D (1/16:ℝ) with hr|hr
      · rw [min_eq_left hr] at hd;linarith
      · rwa [min_eq_right hr] at hd
    have ht : 0 ≤ tap P N x i := by
      by_contra! h'
      have hv := g.active i hi
      rw [Risk.loss,max_eq_left (neg_nonneg.mpr h'.le)] at hv
      have hf := mul_neg_of_neg_of_pos h' (show 0 < z i + D by linarith [strict g h hN hi])
      nlinarith
    simp [Risk.loss,max_eq_right (neg_nonpos.mpr ht)]

#print axioms noDown
#print axioms noUp
#print axioms apart
#print axioms isolate
#print axioms arcs
#print axioms strict
#print axioms retarget
end
end Periodic.Isolate
