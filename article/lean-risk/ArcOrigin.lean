import ArcCut

namespace Periodic.ArcOrigin
noncomputable section
open Set ArcSecant ArcContact ArcSigns
set_option maxHeartbeats 2800000

variable {p : ℝ → ℝ} {q x z t e T E : ℕ → ℝ} {ℓ : ℝ}

theorem falling (c : ConvexOn ℝ (Ici 0) p) (j : ℕ) :
    knots p (j+1)-knots p (j+2) ≤ knots p j-knots p (j+1) := by
  have g := c.2 (show (j:ℝ) ∈ Ici 0 from mem_Ici.mpr (Nat.cast_nonneg _))
    (show ((j+2:ℕ):ℝ) ∈ Ici 0 from mem_Ici.mpr (Nat.cast_nonneg _))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at g
  rw [show 1/2*(j:ℝ)+1/2*((j+2:ℕ):ℝ)=((j+1:ℕ):ℝ) by push_cast;ring] at g
  unfold knots
  linarith only [g]

theorem data (w : Contact q x z t e) (h₀ : q 0=1) (h₁ : 1-q 1=ℓ)
    (h₂ : ∀ i, q (i+1)-q (i+2) ≤ q i-q (i+1)) (hl : 0 ≤ ℓ)
    (ha : 0 < x 0) (hb : 0 < x 1)
    (top : 0.40808+(e 0)^2 ≤ (1-t 0)^2)
    (sec : 0.23621*(3+1.256*ℓ) < t 0*(1-e 0)*(3-ℓ*(1+t 0-e 0)))
    (nxt : t 1*(1-e 1)*(3-5*ℓ) ≤ e 0*(1-t 0)*(3-ℓ*(2+t 0-e 0))) :
    ArcCut.Data (t 0) (e 0) (t 1) (e 1) ℓ := by
  refine ⟨(w.left 0).1,(w.left 0).2,(w.right 0).1,(w.left 1).2,hl,top,sec,nxt,?_⟩
  intro C L hC hL hr
  have v : e 1 ≤ C := by
    rcases hr with he|⟨he,hr⟩|hr
    · exact (universal w 1).le.trans he
    · apply le_trans (medium w (j:=1) ?_).le he
      linarith only [h₀,h₁,h₂ 0,h₂ 1,h₂ 2,hL,hr]
    · apply le_trans (gentle w (j:=1) ?_).le hC
      linarith only [h₀,h₁,h₂ 0,h₂ 1,h₂ 2,hL,hr]
  refine ⟨v,?_⟩
  have m := w.balance 0
  unfold SixArcs.h at m
  by_cases k : 0 < e 1
  · have hs := w.block _ ((w.sign 1).mp k).le
    linarith only [m,w.block 0 ha.le,w.block 1 hb.le,hs,pow_le_pow_left₀ k.le v 2]
  have he : e 1 = 0 := le_antisymm (le_of_not_gt k) (w.right 1).1
  rw [he] at m
  linarith only [m,w.block 0 ha.le,w.block 1 hb.le,(w.sample 2).1,
    pow_le_pow_left₀ (by norm_num) hC 2]

theorem excludes (hn : p 0=1) (hp : ∀ u ∈ Ici (0:ℝ), 0 < p u) (hm : AntitoneOn p (Ici 0))
    (hc : Continuous p) (c : ConvexOn ℝ (Ici 0) p) (hd : 1-p 1=ℓ) (hl : 0 ≤ ℓ)
    (g : ArcPhysical.Chain p x z) (ha : 0 < x 0)
    (a : ∀ i, Arcs (Physical.cells p i) (x i) (x (i+1)) (t i) (e i))
    (ref : ArcAssembly.Flat T E) (hT : 0.314 ≤ T 0 ∧ T 0 ≤ 0.315)
    (hE : 0.248 ≤ E 0 ∧ E 0 ≤ 0.249) (prod : 0.23621 ≤ T 0*(1-E 0))
    (top : 0.40808 ≤ (1-T 0)^2-(E 0)^2)
    (bal : (1-T 0)^2-(E 0)^2 < (1-t 0)^2-(e 0)^2)
    (sec : 0 < x 1 → T 0*(1-E 0)*(3+1.256*ℓ) < t 0*(1-e 0)*(3-ℓ*(1+t 0-e 0))) :
    False := by
  have w := ArcPhysical.contacts hp hm hc g a
  have hb := ArcStart.nextPos w (top.trans bal.le) (by ring)
  have hs := sec hb
  have u := data w (by simpa [knots] using hn) (by simpa [knots] using hd)
    (falling c) hl ha hb (by linarith only [top,bal])
    ((mul_le_mul_of_nonneg_right prod (show 0 ≤ 3+1.256*ℓ by linarith only [hl])).trans_lt hs)
    (ArcNext.comparison hc c hn hd hl (a 0) (a 1) ha.le hb.le)
  obtain ⟨en,sm⟩ := ArcStart.enter (w.left 0).1 (w.left 0).2
    (ArcCut.entry u).le hl hT hE prod top hs bal
  have roots : ArcSecant.Roots p x t e := fun j u v =>
    ⟨(a j).gap,(a j).hitL u.le,(a j).hitR v.le⟩
  exact ArcSecant.obstruction hn hp hm hc c hd sm w roots ha hb ref en

#print axioms falling
#print axioms data
#print axioms excludes
end
end Periodic.ArcOrigin
