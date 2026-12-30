import Mixed
namespace Periodic.MixedRule
noncomputable section
open Horizon Grid Model Anchor Set MeasureTheory Filter Mixed
open scoped Topology
set_option maxHeartbeats 1800000
variable {p f g : ℝ → ℝ} {A V : ℝ} {K : ℕ} {y z : Path} {S : Set ℕ} {R : Path → ℝ}
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

def menu (p : ℝ → ℝ) (S : Set ℕ) (K : ℕ) (A V : ℝ) (y : Path) : Set ℝ :=
  {t | t ≤ OrderRule.floorAt p K A V y ∨ ∃ f, signal f ∧ (∀ j : ℕ, f j ≤ y j + A) ∧
    (∀ j : ℕ, j ∉ S → y j - A ≤ f j) ∧ target p f - V = t}

def rule (p : ℝ → ℝ) (S : Set ℕ) (K : ℕ) (A V : ℝ) (y : Path) := sSup (menu p S K A V y)

theorem inhabited (p : ℝ → ℝ) (S : Set ℕ) (K : ℕ) (A V : ℝ) (y : Path) :
    (menu p S K A V y).Nonempty := ⟨_,Or.inl le_rfl⟩

theorem bounded (hp : Normal p) (hk : mean p ≤ K) (A V : ℝ) (y : Path) :
    BddAbove (menu p S K A V y) := by
  apply (OrderRule.bounded hp hk A V y).mono
  rintro _ (h|⟨f,hf,h,_,rfl⟩)
  · exact Or.inl h
  · exact Or.inr ⟨f,hf,h,rfl⟩

theorem monotone (hp : Normal p) (hk : mean p ≤ K) (A V : ℝ) :
    respects S (rule p S K A V) := by
  intro y z h hm
  apply csSup_le_csSup (bounded hp hk A V z) (inhabited p S K A V y)
  rintro _ (hc|⟨f,hf,hb,he,rfl⟩)
  · apply Or.inl
    refine hc.trans ?_
    unfold OrderRule.floorAt
    have e := min_le_min (h 0) (h K)
    linarith
  · exact Or.inr ⟨f,hf,fun i => (hb i).trans (add_le_add (h i) le_rfl),
      fun i hi => (hm i hi) ▸ he i hi,rfl⟩

theorem guarantee (hp : Normal p) (hk : mean p ≤ K) (A : ℝ) :
    Reversal.valid p A (rule p S K A (A + best p S A)) (A + best p S A) := by
  intro f hf e he
  let y : Path := fun j => f j + e j
  let V := A + best p S A
  have h : target p f - V ∈ menu p S K A V y := by
    refine Or.inr ⟨f,hf,?_,fun i _ => by unfold y; linarith [(abs_le.mp (he i)).2],rfl⟩
    intro i
    unfold y
    linarith [(abs_le.mp (he i)).1]
  have hl := le_csSup (bounded (S:=S) hp hk A V y) h
  have hu : sSup (menu p S K A V y) ≤ target p f + V := by
    apply csSup_le (inhabited p S K A V y)
    rintro _ (hc|⟨g,hg,hb,he',rfl⟩)
    · exact hc.trans (OrderRule.floor_le hp hk hf (fun j => add_le_add le_rfl (abs_le.mp (he j)).2) V)
    · have eq : ∀ i : ℕ, g i - f i ≤ 2*A := by
        intro i
        have h' := hb i
        unfold y at h'
        linarith [(abs_le.mp (he i)).2]
      have hv := Mixed.ordered hp hg hf eq (S:=S) (by
        intro i hi
        have hv := he' i hi
        unfold y at hv
        linarith [(abs_le.mp (he i)).1])
      unfold V
      linarith
  change |sSup (menu p S K A V y) - target p f| ≤ V
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def possible (p : ℝ → ℝ) (S : Set ℕ) (A : ℝ) : Set ℝ :=
  {v | ∃ R : Path → ℝ, respects S R ∧ Reversal.valid p A R v}

theorem minimax (hp : Normal p) (hA : 0 ≤ A) (S : Set ℕ) :
    IsLeast (possible p S A) (A + best p S A) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (mean p)
  refine ⟨⟨_,monotone hp hm.le A _,guarantee hp hm.le A⟩,?_⟩
  rintro v ⟨R,hR,hv⟩
  rw [← le_sub_iff_add_le']
  apply csSup_le (show (Mixed.outputs p S A).Nonempty from ⟨_,Mixed.zero hA p S⟩)
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨e,f,w⟩ := Mixed.pair hp hA hv hg
  have t := hR _ _ e (fun j hj => by rw [Pi.neg_apply,f j hj,neg_zero])
  linarith

theorem bank (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hA : 0 ≤ A) (S : Set ℕ) :
    IsLeast (possible (Hat.profile s a l) S A)
      (A + best (Hat.profile s a l) S A) := minimax (Anchor.bank ha hl hn) hA S

#print axioms inhabited
#print axioms bounded
#print axioms monotone
#print axioms guarantee
#print axioms minimax
#print axioms bank
end
end Periodic.MixedRule
