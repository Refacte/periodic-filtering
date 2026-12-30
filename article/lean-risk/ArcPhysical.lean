import ArcQuadratic
import ArcSigns
import ArcSecant
import Tail

namespace Periodic.ArcPhysical
noncomputable section
open Set Physical Frame ArcSigns ArcSecant
set_option maxHeartbeats 2400000

variable {p : ℝ → ℝ} {x z t e T E : ℕ → ℝ} {ℓ : ℝ}

/-- Signal samples and kernel heights, measured from s. As above the
height is doubled and p is normalized to p(0)=1. The jump conditions to
the left of s will be used separately in the entry comparison. -/
structure Chain (p : ℝ → ℝ) (x z : ℕ → ℝ) : Prop where
  sample : ∀ j, -0.0017 ≤ z j ∧ z j ≤ 0
  block : ∀ j, 0 ≤ x j → z j = 0
  balance : ∀ j, Frame.right (cells p j) (x j/2) (x (j+1)/2) +
    Frame.left (cells p (j+1)) (x (j+1)/2) (x (j+2)/2) =
    z j + z (j+2)-2*z (j+1)
  isolated : ∀ j, x (j+1) ≤ 0 → z j = 0 ∧ z (j+2) = 0
  tail : ∀ j, |x (j+1)| ≤ max |x j| (p j/2)

theorem bounds (hm : AntitoneOn p (Ici 0)) (j : ℕ)
    (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    knots p (j+1) ≤ cells p j u ∧ cells p j u ≤ knots p j := by
  have hn : (j:ℝ)+u ∈ Ici (0:ℝ) := mem_Ici.mpr (add_nonneg (Nat.cast_nonneg _) hu.1.le)
  have h₀ : (j:ℝ) ∈ Ici (0:ℝ) := mem_Ici.mpr (Nat.cast_nonneg _)
  have h₁ : ((j+1:ℕ):ℝ) ∈ Ici (0:ℝ) := mem_Ici.mpr (Nat.cast_nonneg _)
  exact ⟨hm hn h₁ (by push_cast; linarith only [hu.2]),hm h₀ hn (by linarith only [hu.1])⟩

theorem contacts (hp : ∀ u ∈ Ici (0:ℝ), 0 < p u) (hm : AntitoneOn p (Ici 0))
    (hc : Continuous p) (g : Chain p x z)
    (a : ∀ i, Arcs (cells p i) (x i) (x (i+1)) (t i) (e i)) :
    ArcContact.Contact (knots p) x z t e := by
  have h (i : ℕ) : Continuous (cells p i) := by unfold cells;fun_prop
  have pos (i : ℕ) : 0 < knots p i := hp _ (mem_Ici.mpr (Nat.cast_nonneg _))
  have hq (i : ℕ) (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : 0 < cells p i u :=
    (pos (i+1)).trans_le (bounds hm i u hu).1
  have m (j : ℕ) := moments (h j) (hq j) (a j)
  have b (j : ℕ) (hu : 0 ≤ x j) (hv : 0 ≤ x (j+1)) :=
    ArcQuadratic.two (h j) (bounds hm j) (a j).tl (a j).el (a j).gap
      ((a j).hitL hu) ((a j).hitR hv)
  refine ⟨pos,fun j => ⟨(a j).tl,by linarith only [(a j).gap,(a j).el]⟩,
    fun j => ⟨(a j).el,by linarith only [(a j).gap,(a j).tl]⟩,g.sample,g.block,fun j => (a j).elive,
    ?_,?_,g.isolated,?_,?_,fun j u v => (b j u.le v).1.2,fun j u v => (b j u v.le).2.2,?_⟩
  · intro j hj
    exact le_antisymm (le_of_not_gt (fun v => hj.not_gt ((a j).tlive.mp v))) (a j).tl
  · intro j
    unfold SixArcs.h
    linarith only [g.balance j,(m j).2,(m (j+1)).1]
  · intro j u
    rcases le_total 0 (x (j+1)) with v|v
    · exact (b j u.le v).1.1
    have he : e j = 0 :=
      le_antisymm (le_of_not_gt (fun k => v.not_gt ((a j).elive.mp k))) (a j).el
    rw [he,sub_zero,mul_one]
    exact ArcQuadratic.singleLeft (h j) (fun r hr => (bounds hm j r hr).1)
      ⟨(a j).tlive.mpr u,by linarith only [(a j).gap,(a j).el]⟩ v ((a j).hitL u.le)
  · intro j v
    rcases le_total 0 (x j) with u|u
    · exact (b j u v.le).2.1
    have ht : t j = 0 :=
      le_antisymm (le_of_not_gt (fun k => u.not_gt ((a j).tlive.mp k))) (a j).tl
    rw [ht,sub_zero,mul_one]
    exact ArcQuadratic.singleRight (h j) (fun r hr => (bounds hm j r hr).1)
      ⟨(a j).elive.mpr v,by linarith only [(a j).gap,(a j).tl]⟩ u ((a j).hitR v.le)
  · intro j hv
    by_contra! hy
    have hx : 0 < x (j+1) := by linarith only [hy,pos (j+1)]
    have ht := g.tail (j+1)
    change |x (j+2)| ≤ max |x (j+1)| (knots p (j+1)/2) at ht
    rw [abs_of_pos hx,max_eq_left hy.le] at ht
    have he := Tail.left_pos (h (j+1)) (pos (j+1))
      (fun r hr => (bounds hm (j+1) r hr).2)
      (show knots p (j+1)/4 < x (j+1)/2 by linarith only [hy])
      (show -(x (j+1)/2) ≤ x (j+2)/2 by linarith only [(abs_le.mp ht).1])
    unfold SixArcs.h at hv
    linarith only [hv,he,(m j).2,g.balance j,g.block _ hx.le,(g.sample j).2,(g.sample (j+2)).2]

theorem obstruction {t₀ e₀ : ℝ}
    (hn : p 0=1) (hp : ∀ u ∈ Ici (0:ℝ), 0 < p u) (hm : AntitoneOn p (Ici 0))
    (hc : Continuous p) (c : ConvexOn ℝ (Ici 0) p) (hd : 1-p 1=ℓ) (hl : ℓ ≤ 0.05)
    (g : Chain p x z)
    (neg : ∀ j, ∃ u ∈ Ioo (0:ℝ) 1, ArcSecant.K p x j u < 0)
    (ha : 0 < x 0) (hb : 0 < x 1)
    (h₀ : Arcs (cells p 0) (x 0) (x 1) t₀ e₀) (ref : ArcAssembly.Flat T E)
    (ent : ArcEntry.Entry ℓ t₀ e₀ (T 0) (E 0)) : False := by
  have all (j : ℕ) : ∃ t e, Arcs (cells p j) (x j) (x (j+1)) t e :=
    arcs (by unfold cells;fun_prop) (neg j)
  choose t e he using all
  let r : ℕ → ℝ := fun j => if j=0 then t₀ else t j
  let s : ℕ → ℝ := fun j => if j=0 then e₀ else e j
  have H (j : ℕ) : Arcs (cells p j) (x j) (x (j+1)) (r j) (s j) := by
    by_cases hj : j=0
    · subst j
      exact h₀
    · simpa [r,s,hj] using he j
  have roots : ArcSecant.Roots p x r s := fun j u v =>
    ⟨(H j).gap,(H j).hitL u.le,(H j).hitR v.le⟩
  exact ArcSecant.obstruction hn hp hm hc c hd hl (contacts hp hm hc g H) roots ha hb ref ent

#print axioms bounds
#print axioms contacts
#print axioms obstruction
end
end Periodic.ArcPhysical
