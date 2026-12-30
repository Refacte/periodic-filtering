import MonoGrid
import FiniteDual
import Tail
import Curvature
import AllWidths

namespace Periodic.MonoClip
noncomputable section
open Frame Grid Set
set_option maxHeartbeats 1800000
variable {N : ℕ} {p : ℝ → ℝ} {D t : ℝ} {x z : Path}

theorem estimates (hp : Continuous p) (hq : ∀ t ∈ Ioo (0:ℝ) N, 0 < p t)
    (hm : AntitoneOn p (Icc (0:ℝ) N)) (g : Stationary (Physical.cells p) N D x z) :
    MonoGrid.Bounds (Physical.cells p) N x (fun j => p j) := by
  have hc := FiniteDual.continuous_cells hp N
  have he := Cutoff.positive hq
  have h := Dual.lawful hc he x
  have pos : ∀ j : ℕ, 0 < j → j < N → 0 < p j :=
    fun j hj hn => hq j ⟨by exact_mod_cast hj,by exact_mod_cast hn⟩
  have high (j : ℕ) (hj : j < N) (i : ℕ) (hji : j ≤ i) (hi : i < N)
      (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : Physical.cells p i u ≤ p j := by
    have il : (i:ℝ)+1 ≤ N := by exact_mod_cast (show i+1 ≤ N from hi)
    have jl : (j:ℝ) ≤ i := by exact_mod_cast hji
    exact hm ⟨Nat.cast_nonneg _,by exact_mod_cast hj.le⟩
      (show (i:ℝ)+u ∈ Icc (0:ℝ) N from ⟨add_nonneg (Nat.cast_nonneg _) hu.1.le,
        by linarith [hu.2]⟩) (by linarith [hu.1])
  have low (j : ℕ) (hj : j < N) (i : ℕ) (hij : i < j)
      (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : p j ≤ Physical.cells p i u := by
    have il : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hij)
    have jl : (j:ℝ) ≤ N := by exact_mod_cast hj.le
    exact hm (show (i:ℝ)+u ∈ Icc (0:ℝ) N from ⟨add_nonneg (Nat.cast_nonneg _) hu.1.le,
      by linarith [hu.2]⟩) ⟨Nat.cast_nonneg _,jl⟩ (by linarith [hu.2])
  refine ⟨pos,?_,?_,?_,?_⟩
  · intro j hj0 hj hb
    exact Tail.limit g h hc he hj (pos j hj0 hj) (high j hj) hj0 hb
  · intro j hj hy hz b hb eb
    exact Curvature.single (hc j (by omega)) (he j (by omega)) (low _ hj j (by omega)) hy hz hb eb
  · intro j hj0 hj hx hy hz ht a ha b hb ea eb
    rw [tap,if_pos (by omega : j < N),if_pos hj0,add_comm] at ht
    unfold B at ea
    rw [Nat.sub_add_cancel hj0] at ea
    exact Curvature.pair (hc (j-1) (by omega)) (he (j-1) (by omega))
      (hc j (by omega)) (he j (by omega)) (low _ hj (j-1) (by omega))
      (low _ hj j (by omega)) hx hy hz ht ha hb ea eb
  · intro j hj0 hj q hq' hx hy
    exact Tail.price (hc j hj) (pos j hj0 hj) (high j hj j le_rfl hj) hq' hx hy

theorem strict (hn : 1 ≤ N) (hp : Continuous p) (hq : ∀ t ∈ Ioo (0:ℝ) N, 0 < p t)
    (hm : AntitoneOn p (Icc (0:ℝ) N)) (g : Stationary (Physical.cells p) N D x z)
    (ht : t ∈ Icc (0:ℝ) (1/10)) (he : MonoRoot.F t = 0) {i : ℕ} (hi : i ≤ N) :
    -t^2 < z i :=
  MonoGrid.bound g (Dual.lawful (FiniteDual.continuous_cells hp N) (Cutoff.positive hq) x)
    (estimates hp hq hm g) hn ht he hi

theorem retarget (hn : 1 ≤ N) (hp : Continuous p) (hq : ∀ t ∈ Ioo (0:ℝ) N, 0 < p t)
    (hm : AntitoneOn p (Icc (0:ℝ) N)) (g : Stationary (Physical.cells p) N D x z)
    (ht : t ∈ Icc (0:ℝ) (1/10)) (he : MonoRoot.F t = 0)
    {d : ℝ} (hd : min D (t^2) ≤ d) (hu : d ≤ D) : Stationary (Physical.cells p) N d x z := by
  refine ⟨g.ends,fun i hi => ⟨?_,(g.box i hi).2⟩,?_,g.balance⟩
  · have h' := strict hn hp hq hm g ht he hi
    have hb := (g.box i hi).1
    rcases le_total D (t^2:ℝ) with hr|hr
    · rw [min_eq_left hr] at hd;linarith
    · rw [min_eq_right hr] at hd;linarith
  · intro i hi
    rw [g.active i hi]
    rcases hu.eq_or_lt with ee|ee
    · rw [ee]
    have hl : (t^2:ℝ) ≤ d := by
      rcases le_total D (t^2:ℝ) with hr|hr
      · rw [min_eq_left hr] at hd;linarith
      · rwa [min_eq_right hr] at hd
    have tapPos : 0 ≤ tap (Physical.cells p) N x i := by
      by_contra! h'
      have hv := g.active i hi
      rw [Risk.loss,max_eq_left (neg_nonneg.mpr h'.le)] at hv
      have hf := mul_neg_of_neg_of_pos h' (show 0 < z i + D by linarith [strict hn hp hq hm g ht he hi])
      nlinarith
    simp [Risk.loss,max_eq_right (neg_nonpos.mpr tapPos)]

open FiniteDual
theorem strong (hn : 1 ≤ N) (hp : Continuous p)
    (hq : ∀ t ∈ Set.Ioo (0:ℝ) N, 0 < p t) (hD : 0 ≤ D)
    (hm : AntitoneOn p (Icc (0:ℝ) N)) (ht : t ∈ Icc (0:ℝ) (1/10)) (heq : MonoRoot.F t = 0) :
    ∃ (x : Path) (f : ℝ → ℝ), Quartic.admits N x ∧
      f 0 = 0 ∧ f N = 0 ∧
      (∀ i : ℕ, i ≤ N → -(t^2:ℝ) < f i ∧ f i ≤ 0) ∧
      (∀ i : ℕ, i ≤ N → f i < 0 →
        2 ≤ i ∧ i+2 ≤ N ∧ f (↑(i-1:ℕ)) = 0 ∧ f (↑(i+1:ℕ)) = 0) ∧
      ∀ d, min D (t^2) ≤ d → d ≤ D →
        feasible N d f ∧
        (∫ t in (0:ℝ)..(N:ℝ), f t * p t) = J (Physical.cells p) N d x ∧
        IsGreatest (outputs p N d) (J (Physical.cells p) N d x) ∧
        J (Physical.cells p) N d x = J (Physical.cells p) N D x ∧
        ∀ y, Quartic.admits N y → J (Physical.cells p) N d x ≤ J (Physical.cells p) N d y := by
  have hc := continuous_cells hp N
  have he := Cutoff.positive hq
  obtain ⟨x,z,g⟩ := KKT.exists_pair hn hD hc he
  have hx := g.ends
  have hw := Dual.joins hc he g
  obtain ⟨f,hf,hl,eq,hval⟩ := Glue.exists_signal hn hw
  have hy := Dual.lawful hc he x
  have h0 := Contacts.endpoints g hy hn
  have e0 := (hval 0 (by omega)).trans h0.1
  rw [Nat.cast_zero] at e0
  refine ⟨x,f,hx,e0,(hval N le_rfl).trans h0.2,?_,?_,?_⟩
  · intro i hi
    rw [hval i hi]
    exact ⟨strict hn hp hq hm g ht heq hi,(g.box i hi).2⟩
  · intro i hi hs
    rw [hval i hi] at hs
    obtain ⟨m,n,u,v,_⟩ := Isolate.isolate g hy hn hi hs
    exact ⟨m,n,(hval _ (by omega)).trans u,(hval _ (by omega)).trans v⟩
  · intro d hd hu
    have gd := retarget hn hp hq hm g ht heq hd hu
    have ev := (Dual.equality hc he gd).symm.trans (Dual.equality hc he g)
    have hmin := Dual.minimal hn hc he gd
    have hv : feasible N d f := ⟨hf,hl,fun i hi => by rw [hval i hi]; exact gd.box i hi⟩
    have val := (GlobalSum.apply_cells hp hf.continuous N _ eq).trans (Dual.equality hc he gd)
    refine ⟨hv,val,⟨⟨f,hv,val⟩,?_⟩,ev,hmin⟩
    rintro _ ⟨u,hu',rfl⟩
    exact weak hp hu' hx

theorem clipping (hn : 1 ≤ N) (hp : Continuous p)
    (hq : ∀ t ∈ Set.Ioo (0:ℝ) N, 0 < p t) (hD : 0 ≤ D)
    (hm : AntitoneOn p (Icc (0:ℝ) N)) (ht : t ∈ Icc (0:ℝ) (1/10)) (heq : MonoRoot.F t = 0) :
    optimum p N D = optimum p N (min D (t^2)) := by
  obtain ⟨x,f,_,_,_,_,_,h⟩ := strong hn hp hq hD hm ht heq
  obtain ⟨_,_,g,_,_⟩ := h D (min_le_left _ _) le_rfl
  obtain ⟨_,_,g',e,_⟩ := h _ le_rfl (min_le_left _ _)
  exact g.csSup_eq.trans (e.symm.trans g'.csSup_eq.symm)

theorem positive_taps (hn : 1 ≤ N) (hp : Continuous p) (hq : ∀ t ∈ Ioo (0:ℝ) N, 0 < p t)
    (hm : AntitoneOn p (Icc (0:ℝ) N)) (ht : t ∈ Icc (0:ℝ) (1/10)) (he : MonoRoot.F t = 0)
    (hD : t^2 ≤ D) (hx : Quartic.admits N x)
    (hmin : ∀ y, Quartic.admits N y → J (Physical.cells p) N D x ≤ J (Physical.cells p) N D y) :
    ∀ i ≤ N, 0 ≤ tap (Physical.cells p) N x i := by
  obtain ⟨z,g⟩ := KKT.pair ((sq_nonneg _).trans hD) (continuous_cells hp N) (Cutoff.positive hq) hx hmin
  intro i hi
  by_contra! hb
  have ea := g.active i hi
  rw [Risk.loss,max_eq_left (neg_nonneg.mpr hb.le)] at ea
  have hf := strict hn hp hq hm g ht he hi
  have hv := mul_neg_of_neg_of_pos hb (show 0 < z i + D by linarith)
  nlinarith

theorem tapered {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k : ℕ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hD : 0 ≤ D)
    (ht : t ∈ Icc (0:ℝ) (1/10)) (he : MonoRoot.F t = 0) :
    let p := Hat.recent s a l k
    Objective.optimum p (Quartic.admits (5*k)) D =
      Objective.optimum p (Quartic.admits (5*k)) (min D (t^2)) := by
  obtain ⟨hc,_,hq⟩ := Cutoff.recent ha hl hn hk
  obtain ⟨_,_,_,_,v⟩ := AllWidths.target ha hl hn hk hD
  obtain ⟨_,_,_,_,w⟩ := AllWidths.target ha hl hn hk (le_min hD (sq_nonneg t))
  have hm : AntitoneOn (Hat.recent s a l k) (Icc (0:ℝ) ((5*k:ℕ):ℝ)) :=
    fun _ _ _ _ h => Theory.mono ha hl true k h
  exact v.trans ((clipping (by omega) hc hq hD hm ht he).trans w.symm)

#print axioms estimates
#print axioms strict
#print axioms retarget
#print axioms strong
#print axioms clipping
#print axioms positive_taps
#print axioms tapered
end
end Periodic.MonoClip
