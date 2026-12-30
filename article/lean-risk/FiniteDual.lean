import Dual
import Glue
import GlobalSum
import Cutoff

namespace Periodic.FiniteDual
noncomputable section
open Frame Grid
set_option maxHeartbeats 1500000
variable {N : ℕ} {D : ℝ} {x : Path} {p f : ℝ → ℝ}

def feasible (N : ℕ) (D : ℝ) (f : ℝ → ℝ) :=
  Differentiable ℝ f ∧ LipschitzWith 1 (deriv f) ∧
    ∀ i : ℕ, i ≤ N → -D ≤ f i ∧ f i ≤ 0

def outputs (p : ℝ → ℝ) (N : ℕ) (D : ℝ) : Set ℝ :=
  {y | ∃ f, feasible N D f ∧ (∫ t in (0:ℝ)..(N:ℝ), f t * p t) = y}

def optimum (p : ℝ → ℝ) (N : ℕ) (D : ℝ) : ℝ := sSup (outputs p N D)

theorem continuous_cells (hp : Continuous p) (N : ℕ) :
    ∀ i < N, Continuous (Physical.cells p i) :=
  fun _ _ => hp.comp (continuous_const.add continuous_id)

theorem restrict (hf : Differentiable ℝ f) (hl : LipschitzWith 1 (deriv f)) (N : ℕ) :
    Weak.joins N (Physical.cells f) (fun i => f i) (fun i => deriv f i) := by
  intro i _
  refine ⟨fun t => (Physical.shift_deriv hf i t).differentiableAt,Physical.lip hf hl i,?_,?_,?_,?_⟩
  · simp [Physical.cells]
  · simp [Physical.cells]
  · rw [(Physical.shift_deriv hf i 0).deriv,add_zero]
  · rw [(Physical.shift_deriv hf i 1).deriv];simp

theorem weak (hp : Continuous p) (hf : feasible N D f) (hx : Quartic.admits N x) :
    (∫ t in (0:ℝ)..(N:ℝ), f t * p t) ≤ J (Physical.cells p) N D x := by
  rw [GlobalSum.identity hp hf.1.continuous]
  exact Weak.weak (continuous_cells hp N) (restrict hf.1 hf.2.1 N) hf.2.2 hx

/-- One global C^{1,1} signal and one minimizer serve simultaneously
at every width in [min(D,1/16),D], including the case N=1. -/
theorem strong (hn : 1 ≤ N) (hp : Continuous p)
    (hq : ∀ t ∈ Set.Ioo (0:ℝ) N, 0 < p t) (hD : 0 ≤ D) :
    ∃ (x : Path) (f : ℝ → ℝ), Quartic.admits N x ∧
      f 0 = 0 ∧ f N = 0 ∧
      (∀ i : ℕ, i ≤ N → -(1/16:ℝ) < f i ∧ f i ≤ 0) ∧
      (∀ i : ℕ, i ≤ N → f i < 0 →
        2 ≤ i ∧ i+2 ≤ N ∧ f (↑(i-1:ℕ)) = 0 ∧ f (↑(i+1:ℕ)) = 0) ∧
      ∀ d, min D (1/16) ≤ d → d ≤ D →
        feasible N d f ∧
        (∫ t in (0:ℝ)..(N:ℝ), f t * p t) = J (Physical.cells p) N d x ∧
        IsGreatest (outputs p N d) (J (Physical.cells p) N d x) ∧
        J (Physical.cells p) N d x = J (Physical.cells p) N D x ∧
        ∀ y, Quartic.admits N y → J (Physical.cells p) N d x ≤ J (Physical.cells p) N d y := by
  have hc := continuous_cells hp N
  have he := Cutoff.positive hq
  obtain ⟨x,z,hx,hz,h⟩ := Dual.common hn hc he hD
  have g := (h D (min_le_left _ _) le_rfl).1
  have hw := Dual.joins hc he g
  obtain ⟨f,hf,hl,eq,hval⟩ := Glue.exists_signal hn hw
  have hy := Dual.lawful hc he x
  have h0 := Contacts.endpoints g hy hn
  have e0 := (hval 0 (by omega)).trans h0.1
  rw [Nat.cast_zero] at e0
  refine ⟨x,f,hx,e0,(hval N le_rfl).trans h0.2,?_,?_,?_⟩
  · intro i hi
    rw [hval i hi]
    exact hz i hi
  · intro i hi hs
    rw [hval i hi] at hs
    obtain ⟨m,n,u,v,_⟩ := Isolate.isolate g hy hn hi hs
    exact ⟨m,n,(hval _ (by omega)).trans u,(hval _ (by omega)).trans v⟩
  · intro d hd hu
    obtain ⟨gd,ev,hm⟩ := h d hd hu
    have hv : feasible N d f := ⟨hf,hl,fun i hi => by rw [hval i hi]; exact gd.box i hi⟩
    have val := (GlobalSum.apply_cells hp hf.continuous N _ eq).trans (Dual.equality hc he gd)
    refine ⟨hv,val,⟨⟨f,hv,val⟩,?_⟩,ev,hm⟩
    rintro _ ⟨u,hu',rfl⟩
    exact weak hp hu' hx

theorem clipping (hn : 1 ≤ N) (hp : Continuous p)
    (hq : ∀ t ∈ Set.Ioo (0:ℝ) N, 0 < p t) (hD : 0 ≤ D) :
    optimum p N D = optimum p N (min D (1/16)) := by
  obtain ⟨x,f,_,_,_,_,_,h⟩ := strong hn hp hq hD
  obtain ⟨_,_,g,_,_⟩ := h D (min_le_left _ _) le_rfl
  obtain ⟨_,_,g',e,_⟩ := h _ le_rfl (min_le_left _ _)
  exact g.csSup_eq.trans (e.symm.trans g'.csSup_eq.symm)

theorem kernel (hn : 1 ≤ N) (hp : Continuous p)
    (hq : ∀ t ∈ Set.Ioo (0:ℝ) N, 0 < p t)
    (hs : ∀ t, (N:ℝ) ≤ t → p t = 0) (hD : 0 ≤ D) :
    ∃ x, Quartic.admits N x ∧ (∀ d, min D (1/16) ≤ d → d ≤ D →
      Objective.optimum p (Quartic.admits N) d = optimum p N D ∧
      Objective.J p x d = optimum p N D) := by
  obtain ⟨x,f,hx,_,_,_,_,h⟩ := strong hn hp hq hD
  obtain ⟨_,_,g,_,_⟩ := h D (min_le_left _ _) le_rfl
  refine ⟨x,hx,?_⟩
  intro d hd hu
  obtain ⟨_,_,_,e,hm⟩ := h d hd hu
  have v := e.trans g.csSup_eq.symm
  exact ⟨(Cutoff.transfer hn hp hs hx hm).trans v,(Cutoff.equal hn hp hs hx d).trans v⟩

#print axioms continuous_cells
#print axioms restrict
#print axioms weak
#print axioms strong
#print axioms clipping
#print axioms kernel
end
end Periodic.FiniteDual
