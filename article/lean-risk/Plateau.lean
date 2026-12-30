import FiniteDual

namespace Periodic.Plateau
noncomputable section
open Grid Frame FiniteDual Finset
set_option maxHeartbeats 1500000
variable {p : ℝ → ℝ} {N : ℕ} {P : Physical.Cells} {D d : ℝ} {x z u : Path}

def Clean (P : Physical.Cells) (N : ℕ) (x : Path) :=
  ∀ i ≤ N, 0 ≤ tap P N x i

def Least (P : Physical.Cells) (N : ℕ) (d : ℝ) (x : Path) :=
  Quartic.admits N x ∧ ∀ y, Quartic.admits N y → J P N d x ≤ J P N d y

theorem same_samples (hn : 1 ≤ N) (g : Stationary P N D x z)
    (v : Stationary P N d x u) (h : Contacts.Lawful P N x) :
    ∀ j ≤ N, z j = u j := by
  obtain ⟨a,b⟩ := Contacts.endpoints g h hn
  obtain ⟨a',b'⟩ := Contacts.endpoints v h hn
  have r : ∀ i : ℕ, i < N → z (i+1) - u (i+1) - (z i - u i) = z 1 - u 1 := by
    intro i
    induction i with
    | zero => intro _; simp [a,a']
    | succ i ih =>
      intro hi
      have h₁ := g.balance (i+1) (by omega) hi
      have h₂ := v.balance (i+1) (by omega) hi
      rw [Nat.add_sub_cancel] at h₁ h₂
      linarith only [ih (by omega),h₁,h₂]
  have e : ∀ i : ℕ, i ≤ N → z i - u i = i*(z 1 - u 1) := by
    intro i
    induction i with
    | zero => intro _; simp [a,a']
    | succ i ih =>
      intro hi
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [ih (by omega),r i hi]
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have w := e N le_rfl
  rw [b,b',sub_self] at w
  have t := (mul_eq_zero.mp w.symm).resolve_left hN
  intro i hi
  exact sub_eq_zero.mp (by rw [e i hi,t,mul_zero])

theorem cost (h : Clean P N x) (D d : ℝ) : J P N D x = J P N d x := by
  have w : ∑ i ∈ range (N+1), Risk.loss (tap P N x i) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact max_eq_right (neg_nonpos.mpr (h i (Nat.lt_succ_iff.mp (mem_range.mp hi))))
  simp [J,w]

theorem value (hn : 1 ≤ N) (hp : Continuous p) (hq : ∀ t ∈ Set.Ioo (0:ℝ) N, 0 < p t)
    (hd : 0 ≤ d) (hx : Least (Physical.cells p) N d x) :
    J (Physical.cells p) N d x = optimum p N d := by
  obtain ⟨y,_,hy,_,_,_,_,e⟩ := strong hn hp hq hd
  obtain ⟨_,_,hw,_,hm⟩ := e d (min_le_left _ _) le_rfl
  exact (le_antisymm (hx.2 y hy) (hm x hx.1)).trans hw.csSup_eq.symm

theorem lower (hn : 1 ≤ N) (hp : Continuous p) (hq : ∀ t ∈ Set.Ioo (0:ℝ) N, 0 < p t)
    (hd : 0 ≤ d) (hx : Quartic.admits N x) :
    optimum p N d ≤ J (Physical.cells p) N d x := by
  obtain ⟨y,_,_,_,_,_,_,e⟩ := strong hn hp hq hd
  obtain ⟨_,_,hw,_,hm⟩ := e d (min_le_left _ _) le_rfl
  exact hw.csSup_eq.trans_le (hm x hx)

/-- A single solve decides the exact least clipping width of this record.
Below it every minimizing vector of taps has a negative entry. -/
theorem threshold (hn : 1 ≤ N) (hp : Continuous p)
    (hq : ∀ t ∈ Set.Ioo (0:ℝ) N, 0 < p t)
    (g : Stationary (Physical.cells p) N (1/16) x z) :
    ∃ m ≤ N, -z m ∈ Set.Ico (0:ℝ) (1/16) ∧
      (∀ i ≤ N, -z i ≤ -z m) ∧
      ∀ d : ℝ, 0 ≤ d →
        (optimum p N d = optimum p N (1/16) ↔ -z m ≤ d) ∧
        ((∃ y, Least (Physical.cells p) N d y ∧ Clean (Physical.cells p) N y) ↔ -z m ≤ d) := by
  have hc := continuous_cells hp N
  have he := Cutoff.positive hq
  have hl := Dual.lawful hc he x
  have hm := Dual.minimal hn hc he g
  have ha := Dual.positive_taps hn hc he le_rfl g.ends hm
  have hh : Clean (Physical.cells p) N x := ha
  have ev := value hn hp hq (by norm_num : (0:ℝ) ≤ 1/16) (x:=x) ⟨g.ends,hm⟩
  obtain ⟨m,h₁,h₂⟩ := exists_max_image (range (N+1)) (fun i => -z i)
    ⟨0,mem_range.mpr (by omega)⟩
  have h₃ := Nat.lt_succ_iff.mp (mem_range.mp h₁)
  have hmax : ∀ i ≤ N, -z i ≤ -z m := fun i hi => h₂ i (mem_range.mpr (by omega))
  refine ⟨m,h₃,⟨neg_nonneg.mpr (g.box _ h₃).2,by linarith [Isolate.strict g hl hn h₃]⟩,hmax,?_⟩
  intro d hd
  have e := (cost hh d (1/16)).trans ev
  have ub := (lower hn hp hq hd g.ends).trans_eq e
  have fwd : optimum p N d = optimum p N (1/16) → -z m ≤ d := by
    intro eq
    obtain ⟨u,v⟩ := KKT.pair hd hc he g.ends (fun y hy =>
      (e.trans eq.symm).trans_le (lower hn hp hq hd hy))
    rw [same_samples hn g v hl m h₃]
    linarith [(v.box m h₃).1]
  have rev : -z m ≤ d → Least (Physical.cells p) N d x := by
    intro hw
    have v : Stationary (Physical.cells p) N d x z := by
      refine ⟨g.ends,fun i hi => ⟨by linarith [hmax i hi],(g.box i hi).2⟩,?_,g.balance⟩
      intro i hi
      rw [g.active i hi]
      simp [Risk.loss,max_eq_right (neg_nonpos.mpr (ha i hi))]
    exact ⟨g.ends,Dual.minimal hn hc he v⟩
  refine ⟨⟨fwd,fun hw => (value hn hp hq hd (rev hw)).symm.trans e⟩,?_,fun hw => ⟨x,rev hw,hh⟩⟩
  rintro ⟨y,hv,hy⟩
  apply fwd
  refine le_antisymm ub ?_
  rw [← value hn hp hq hd hv, cost hy d (1/16)]
  exact lower hn hp hq (by norm_num) hv.1

#print axioms same_samples
#print axioms cost
#print axioms value
#print axioms lower
#print axioms threshold
end
end Periodic.Plateau
