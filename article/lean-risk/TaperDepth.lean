import TaperStart

namespace Periodic.TaperDepth
noncomputable section
open Grid Frame Set TaperMoment TaperLoss TaperEnd TaperStart
set_option maxHeartbeats 2300000
variable {D : ℝ} {N i s : ℕ} {p : ℝ → ℝ} {x z : Path}

/-- Local persistence is the only density test beyond monotonicity.
The small first-cell loss must leave a second cell with sufficient density
at its entrance and one of the three coupled moment estimates. -/
def Protected (p : ℝ → ℝ) (N s : ℕ) :=
  ∀ Y : ℝ, 0 ≤ Y → Y + strip (Physical.cells p s) (p s) < 0.015 →
    s+1 < N ∧ 0.69*p s ≤ p (↑(s+1:ℕ)) ∧ Rows Y (loss (Physical.cells p (s+1)) (p s))

def Persistence (p : ℝ → ℝ) (N : ℕ) :=
  ∀ s : ℕ, 0 < s → s < N → Protected p N s

theorem high (hm : AntitoneOn p (Icc (0:ℝ) N)) (hs : s < N) :
    ∀ j, s ≤ j → j < N → ∀ u ∈ Ioo (0:ℝ) 1, Physical.cells p j u ≤ p s := by
  intro j hsj hj u hu
  have il : (j:ℝ)+1 ≤ N := by exact_mod_cast (show j+1 ≤ N from hj)
  have jl : (s:ℝ) ≤ j := by exact_mod_cast hsj
  exact hm ⟨Nat.cast_nonneg _,by exact_mod_cast hs.le⟩
    (show (j:ℝ)+u ∈ Icc (0:ℝ) N from ⟨add_nonneg (Nat.cast_nonneg _) hu.1.le,
      by linarith [hu.2]⟩) (by linarith [hu.1])

theorem strict (hn : 1 ≤ N) (hp : Continuous p) (hq : ∀ t ∈ Ioo (0:ℝ) N, 0 < p t)
    (hm : AntitoneOn p (Icc (0:ℝ) N)) (g : Stationary (Physical.cells p) N D x z)
    (hi : i ≤ N) (h : i+1 < N → Protected p N (i+1)) : -(3/2000:ℝ) < z i := by
  by_contra! hd
  have hc := FiniteDual.continuous_cells hp N
  have he := Cutoff.positive hq
  have law := Dual.lawful hc he x
  have bounds := MonoClip.estimates hp hq hm g
  obtain ⟨hs,hx,hy,hx',ha⟩ := central g law bounds hn hi (by linarith)
  let s := i+1
  have pos : 0 < p s := bounds.pos s (by unfold s;omega) hs
  have hu := high hm hs
  obtain ⟨t,r,ht,ht',htr,hr,et,er,hb⟩ := small_arc (hc s hs) (he s hs) hx hy ha
  have b := budget (hc s hs) pos (hu s le_rfl hs) ht ht' hx' hy et
  obtain ⟨hn',hm',hrow⟩ := h hs (x (s+1)/p s) (div_nonneg hy pos.le) b
  have hl (u : ℝ) (hw : u ∈ Ioo (0:ℝ) 1) : 0.69*p s ≤ Physical.cells p s u := by
    have hh : (↑(s+1:ℕ):ℝ) ≤ N := by exact_mod_cast hn'.le
    have hle : (s:ℝ)+u ≤ (↑(s+1:ℕ):ℝ) := by push_cast; linarith [hw.2]
    exact hm'.trans (hm (show (s:ℝ)+u ∈ Icc (0:ℝ) N from
      ⟨add_nonneg (Nat.cast_nonneg _) hw.1.le, hle.trans hh⟩)
      ⟨Nat.cast_nonneg _,hh⟩ hle)
  obtain ⟨w,⟨hw,ew⟩,_⟩ := MonoRoot.critical
  have hz : -0.0017 < z (s+1+1) := by
    linarith only [MonoClip.strict hn hp hq hm g hw ew (show s+1+1 ≤ N from hn'),
      (MonoRoot.location hw ew).2.1.2]
  have hA := second g law hn' (hc s hs) pos hl hx hy (TaperEnd.small hrow) hz ht ht' htr hr et er hb
  exact obstruction g law hc he hn' pos (fun j hj => hu j ((Nat.le_succ s).trans hj)) hy hA hrow

open FiniteDual

/-- Recover one finite maximizing witness with the improved bound at every
protected knot. Only the global clipping consequence needs all knots protected. -/
theorem witness (hn : 1 ≤ N) (hp : Continuous p) (hq : ∀ t ∈ Ioo (0:ℝ) N, 0 < p t)
    (hm : AntitoneOn p (Icc (0:ℝ) N)) (hd : 0 ≤ D) :
    ∃ f, feasible N D f ∧ IsGreatest (outputs p N D) (∫ t in (0:ℝ)..(N:ℝ), f t * p t) ∧
      ∀ i ≤ N, (i+1 < N → Protected p N (i+1)) → -(3/2000:ℝ) < f i := by
  have hc := continuous_cells hp N
  have he := Cutoff.positive hq
  obtain ⟨x,z,g⟩ := KKT.exists_pair hn hd hc he
  obtain ⟨f,hf,hl,eq,hval⟩ := Glue.exists_signal hn (Dual.joins hc he g)
  have hv : feasible N D f :=
    ⟨hf,hl,fun i hi => by rw [hval i hi]; exact g.box i hi⟩
  refine ⟨f,hv,⟨⟨f,hv,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    rw [(GlobalSum.apply_cells hp hf.continuous N _ eq).trans (Dual.equality hc he g)]
    exact weak hp hu g.ends
  · intro i hi h
    rw [hval i hi]
    exact strict hn hp hq hm g hi h

theorem clipping (hn : 1 ≤ N) (hp : Continuous p) (hq : ∀ t ∈ Ioo (0:ℝ) N, 0 < p t)
    (hm : AntitoneOn p (Icc (0:ℝ) N)) (hd : 0 ≤ D) (h : Persistence p N) :
    optimum p N D = optimum p N (min D (3/2000)) := by
  obtain ⟨f,hf,hmax,hz⟩ := witness hn hp hq hm hd
  have hv : feasible N (min D (3/2000)) f := by
    refine ⟨hf.1,hf.2.1,fun i hi => ⟨?_,(hf.2.2 i hi).2⟩⟩
    rcases le_total D (3/2000) with he|he
    · rw [min_eq_left he]
      exact (hf.2.2 i hi).1
    · rw [min_eq_right he]
      exact (hz i hi (h (i+1) (by omega))).le
  have hg : IsGreatest (outputs p N (min D (3/2000))) (∫ t in (0:ℝ)..(N:ℝ), f t * p t) := by
    refine ⟨⟨f,hv,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hmax.2 ⟨u,⟨hu.1,hu.2.1,fun i hi =>
      ⟨(neg_le_neg (min_le_left _ _)).trans (hu.2.2 i hi).1,(hu.2.2 i hi).2⟩⟩,rfl⟩
  exact hmax.csSup_eq.trans hg.csSup_eq.symm

#print axioms high
#print axioms strict
#print axioms witness
#print axioms clipping
end
end Periodic.TaperDepth
