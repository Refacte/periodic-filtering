import Sites
import Crude
import Effective

namespace Periodic.Direct
noncomputable section
open Setup Grid Shell Assemble Quartic Bank Theory Regularity
set_option maxHeartbeats 2000000
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k : ℕ} {D R eps : ℝ}

theorem all_poles (s : Finset ι) (a l : ι → ℝ) (k : ℕ) :
    prof s a l false k = Hat.profile s a l := by
  ext
  simp [prof,w]

theorem records (hk : 1 ≤ k) (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (D : ℝ) :
    Match s a l α (book ha hl true hk D) (book ha hl false hk D) k := by
  constructor
  · intro j
    change A (slow s l) a l false k j = _
    unfold A
    rw [all_poles]
    simp only [slow,Hat.profile,Taper.slowBank,Taper.slow,Finset.sum_filter]
  · intro j
    change prof (slow s l) a l true k j = _ * prof (slow s l) a l false k j
    rw [all_poles]
    rfl
  · intro j
    change Hat.hat (prof s a l false k) j = Hat.hat (prof s a l true k) j + _
    rw [all_poles]
    exact Hat.split_hats s a l hk j

theorem identify (hk : 1 ≤ k) (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (x : Path) (hx : Summable x) (D : ℝ) :
    trueCost (book ha hl false hk D) (build s a l k x) D = Link.risk s a l k x D := by
  let d := book ha hl false hk D
  have hy : Summable (build s a l k x) := hx.add
    (Taper.bank_bound s a l ha hl (α:=α) (by norm_num [α]) (by norm_num [α]) hk).1
  have hr := sums ha hl false hk D _ hy
  have hb : Summable (Moments.weights d.hats (build s a l k x)) :=
    Link.taps hy (hats_sum s a l hl false hk)
  have hh := (Risk.summable_loss hb).mul_left d.width
  have hc : Summable (fun j => d.cell j (build s a l k x j) (build s a l k x (j+1))) := by
    exact (hr.sub hh).congr (fun j => by simp [row,penalty,d])
  have h₁ : d.cell = Link.integral (Hat.profile s a l) :=
    congrArg Link.integral (all_poles s a l k)
  have h₂ : d.hats = Hat.hat (Hat.profile s a l) := congrArg Hat.hat (all_poles s a l k)
  rw [Conclusion.objective d _ _ hc hb,h₁,h₂]
  rfl

theorem small (hk : 1 ≤ k) (hcut : k < 27300000) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hl : ∀ i ∈ s, 0 < l i) (hD : 0 ≤ D)
    (u : Problems (book ha hl true hk D) (book ha hl false hk D) k D R)
    (hs : total s a l ≤ 32*R) (x : Path) (hx : admits (5*k) x) (he : 0 ≤ eps)
    (hex : trueCost (book ha hl true hk D) x D ≤ u.base + eps) :
    0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      upper (1/256) 257 (reserve α (3352*L+M)) * (R/(k:ℝ)^4 + eps) := by
  have hx' := Exhaustion.finite hx
  have hy : Summable (build s a l k x) := hx'.add
    (Taper.bank_bound s a l ha hl (α:=α) (by norm_num [α]) (by norm_num [α]) hk).1
  have hc := Crude.assembly hk ha hl u (records hk ha hl D) (le_min hD (by norm_num))
    (congrArg Link.integral (all_poles s a l k)) rfl x hx'
    (sums ha hl true hk D _ hx') (sums ha hl false hk D _ hy)
  rw [← identify hk ha hl x hx' D]
  constructor
  · apply sub_nonneg.mpr
    apply trial_lower u hy
    rw [build,Taper.bank_zero s a l ha hk (by omega : 0 ≤ 4*k),add_zero,hx.1]
  · apply le_trans _ (Crude.absorb hk hcut u.pos he)
    linarith only [u.cheap,u.pos,hs,hc,hex]

theorem sufficient (hk : 1 ≤ k) (hcut : 27300000 ≤ k) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hl : ∀ i ∈ s, 0 < l i)
    (u : Problems (book ha hl true hk D) (book ha hl false hk D) k D R)
    (hs : total s a l ≤ 32*R) (gp : Sites s a l (book ha hl true hk D) k L M)
    (gd : Sites s a l (book ha hl false hk D) k L M)
    (x : Path) (hx : admits (5*k) x) (he : 0 ≤ eps)
    (hex : trueCost (book ha hl true hk D) x D ≤ u.base + eps) :
    0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      upper (1/256) 257 (reserve α (3352*L+M)) * (R/(k:ℝ)^4 + eps) := by
  have hk3 : 3 ≤ k := by omega
  have hα : 0 < α := by norm_num [α]
  have hu : α ≤ 1/4 := by norm_num [α]
  have hL : 0 ≤ L := by unfold L;positivity
  have hM : 0 ≤ M := by unfold M;positivity
  have hS : 0 ≤ total s a l := by
    refine Finset.sum_nonneg (fun i hi => div_nonneg (ha i hi) ?_)
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hl i hi).le)
  have hm := records hk ha hl D
  obtain ⟨bp⟩ := bounds gp ha hl (by omega) hL
  obtain ⟨bd⟩ := bounds gd ha hl (by omega) hL
  have hv := Exhaustion.finite hx
  obtain ⟨ht,hf,htot⟩ := Taper.bank_bound s a l ha hl hα hu hk
  have hm' : Summable (build s a l k x) := hv.add ht
  rw [← identify hk ha hl x hv D]
  obtain ⟨hb,hw⟩ := inflate (α:=α) (k:=k) (L:=3352*L+M) (by positivity) hS hs he
  obtain ⟨bp'⟩ := raise_budget bp hb
  obtain ⟨bd'⟩ := raise_budget bd hb
  refine comparison (a:=build s a l k x) u hk3 bp' bd' (ShellBound.decay hcut)
    he (by unfold reserve Taper.constant; positivity) hv hx hex hm' ?_
    (contribution hm ha hk x) ⟨_,hf,combine hm x,htot.trans hw⟩
  intro j hj
  simp only [build,Taper.bank_zero s a l ha hk hj,add_zero]

theorem combined (hk : 1 ≤ k) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hl : ∀ i ∈ s, 0 < l i) (hD : 0 ≤ D)
    (u : Problems (book ha hl true hk D) (book ha hl false hk D) k D R)
    (hs : total s a l ≤ 32*R) (x : Path) (hx : admits (5*k) x) (he : 0 ≤ eps)
    (hex : trueCost (book ha hl true hk D) x D ≤ u.base + eps) :
    0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      upper (1/256) 257 (reserve α (3352*L+M)) * (R/(k:ℝ)^4 + eps) := by
  by_cases hc : k < 27300000
  · exact small hk hc ha hl hD u hs x hx he hex
  obtain ⟨⟨gd⟩,⟨gp⟩⟩ := Concrete.both ha hl (show m ≤ k by unfold m;omega) hk hD
  exact sufficient hk (by omega) ha hl u hs gp gd x hx he hex

#print axioms all_poles
#print axioms records
#print axioms identify
#print axioms small
#print axioms sufficient
#print axioms combined
end
end Periodic.Direct
