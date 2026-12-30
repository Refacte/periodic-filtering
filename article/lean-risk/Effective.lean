import Setup
import Link
import ShellBound

namespace Periodic.Effective
noncomputable section
open Setup Grid Shell Assemble Quartic Bank Regularity
set_option maxHeartbeats 1500000

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {p d : Data} {k : ℕ} {D R eps : ℝ}

/-- Quantitative version of Link.estimate for the recovery and site records
used in the explicit construction. -/
theorem sufficient (hk : 27300000 ≤ k) (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (g : Link.Window s a l p d k α D R) (gp : Sites s a l p k L M)
    (gd : Sites s a l d k L M) (x : Path) (hx : admits (5*k) x)
    (he : 0 ≤ eps) (hex : trueCost p x D ≤ g.base + eps) :
    0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      upper (1/256) 257 (reserve α (3352*L+M)) * (R/(k:ℝ)^4 + eps) := by
  have hk3 : 3 ≤ k := le_trans (by norm_num : 3 ≤ (27300000:ℕ)) hk
  have hk' : 1 ≤ k := by omega
  have hα : 0 < α := by norm_num [α]
  have hu : α ≤ 1/4 := by norm_num [α]
  have hL : 0 ≤ L := by unfold L;positivity
  have hM : 0 ≤ M := by unfold M;positivity
  have hS : 0 ≤ total s a l := by
    refine Finset.sum_nonneg (fun i hi => div_nonneg (ha i hi) ?_)
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hl i hi).le)
  have hm : Match s a l α p d k := by
    refine ⟨g.ref,g.ref',?_⟩
    intro j
    rw [g.hats,g.hats']
    exact Hat.split_hats s a l hk' j
  obtain ⟨bp⟩ := bounds gp ha hl (by omega) hL
  obtain ⟨bd⟩ := bounds gd ha hl (by omega) hL
  have hs := Exhaustion.finite hx
  obtain ⟨ht,hf,htot⟩ := Taper.bank_bound s a l ha hl hα hu hk'
  have hm' : Summable (build s a l k x) := hs.add ht
  have hw' : Summable (Realization.coeff s a l k x) :=
    Link.taps hm' (Hat.total_mass s a l hl).summable
  rw [← Link.identify g hw' (gd.sums _ hm')]
  obtain ⟨hb,hw⟩ := inflate (α:=α) (k:=k) (L:=3352*L+M) (by positivity) hS g.scale he
  obtain ⟨bp'⟩ := raise_budget bp hb
  obtain ⟨bd'⟩ := raise_budget bd hb
  refine comparison (a:=build s a l k x) (Link.recover ha hl hk' g) hk3 bp' bd' (ShellBound.decay hk)
    he (by unfold reserve Taper.constant; positivity) hs hx hex hm' ?_
    (contribution hm ha hk' x) ⟨_,hf,combine hm x,htot.trans hw⟩
  intro j hj
  simp only [build,Taper.bank_zero s a l ha hk' hj,add_zero]


/-- Dyadic threshold from the analytical proof. -/
theorem estimate (hk : 2^25 ≤ k) (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (g : Link.Window s a l p d k α D R) (gp : Sites s a l p k L M)
    (gd : Sites s a l d k L M) (x : Path) (hx : admits (5*k) x)
    (he : 0 ≤ eps) (hex : trueCost p x D ≤ g.base + eps) :
    0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      upper (1/256) 257 (reserve α (3352*L+M)) * (R/(k:ℝ)^4 + eps) :=
  sufficient (le_trans (by norm_num : 27300000 ≤ (2:ℕ)^25) hk) ha hl g gp gd x hx he hex

#print axioms sufficient
#print axioms estimate
end
end Periodic.Effective
