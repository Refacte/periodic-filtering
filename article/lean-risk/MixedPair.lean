import MixedMax
namespace Periodic.MixedPair
noncomputable section
open Horizon Grid Model Anchor Set MeasureTheory Filter Mixed
open scoped Topology
set_option maxHeartbeats 2000000
variable {p f g : ℝ → ℝ} {A V : ℝ} {S : Set ℕ} {y : Path}
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

theorem attained (hp : Normal p) (hA : 0 ≤ A) (S : Set ℕ) :
    ∃ g, feasible S A g ∧ target p g = best p S A := by
  have he : (Mixed.outputs p S A).Nonempty := ⟨_,Mixed.zero hA p S⟩
  have hb : BddAbove (Mixed.outputs p S A) := by
    refine ⟨value p (1/16),?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact OrderRule.unilateral hp hf.1 hf.2.1 hf.2.2.1
  have hn : 0 ≤ best p S A := le_csSup hb (Mixed.zero hA _ _)
  have seq (n : ℕ) : ∃ f, feasible S A f ∧ best p S A - 1/((n:ℝ)+1) < target p f := by
    obtain ⟨_,⟨f,hf,rfl⟩,hv⟩ := exists_lt_of_lt_csSup he
      (sub_lt_self (best p S A) (by positivity : 0 < 1/((n:ℝ)+1)))
    exact ⟨f,hf,hv⟩
  choose u hu hv using seq
  obtain ⟨B,hB⟩ := MixedMax.bounds (S:=S) (A:=A) hp
  have hc := fun n => hB (u n) (hu n) (by
    have he' : 1/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr (by simp)
    linarith [hv n])
  obtain ⟨f,φ,hf,hl,hφ,ht⟩ := ShiftCompact.extract (u:=u) (fun n => (hu n).1)
    (fun n => (hu n).2.1) hc
  have hfe : feasible S A f := by
    refine ⟨hf,hl,fun j => ?_,fun j hj => ?_⟩
    · exact le_of_tendsto (ht j) (Eventually.of_forall fun n => (hu (φ n)).2.2.1 j)
    · exact ge_of_tendsto (ht j) (Eventually.of_forall fun n => (hu (φ n)).2.2.2 j hj)
  refine ⟨f,hfe,le_antisymm (Mixed.upper hp hfe) ?_⟩
  have hlim := MixedMax.integrals hp (u:=fun n => u (φ n))
    (fun n => (hu (φ n)).1) (fun n => (hu (φ n)).2.1) (fun n => hc (φ n)) ht
  have hz : Tendsto (fun n : ℕ => 1/((φ n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
  have hr := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x:=best p S A)).sub hz)
    hlim (Eventually.of_forall fun n => (hv (φ n)).le)
  simpa using hr

def costs (p : ℝ → ℝ) (A : ℝ) (y : Path) :=
  {v | ∃ R : Path → ℝ, R y ≤ R (-y) ∧ Reversal.valid p A R v}

theorem one (hp : Normal p) (hA : 0 ≤ A) (S : Set ℕ) :
    ∃ y : Path, y ≤ -y ∧ (∀ j ∉ S, y j = 0) ∧
    IsLeast (costs p A y) (A + best p S A) := by
  obtain ⟨g,hg,ht⟩ := attained hp hA S
  obtain ⟨R,hm,hr⟩ := (MixedRule.minimax hp hA S).1
  obtain ⟨e,f,_⟩ := Mixed.pair hp hA hr hg
  refine ⟨_,e,f,⟨R,hm _ _ e (fun j hj => by rw [Pi.neg_apply,f j hj,neg_zero]),hr⟩,?_⟩
  rintro v ⟨Q,hQ,hv⟩
  linarith only [(Mixed.pair hp hA hv hg).2.2,ht,hQ]

theorem bank (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hA : 0 ≤ A) (S : Set ℕ) :
    ∃ y : Path, y ≤ -y ∧ (∀ j ∉ S, y j = 0) ∧
    IsLeast (costs (Hat.profile s a l) A y) (A + best (Hat.profile s a l) S A) :=
  one (Anchor.bank ha hl hn) hA S

#print axioms attained
#print axioms one
#print axioms bank
end
end Periodic.MixedPair
