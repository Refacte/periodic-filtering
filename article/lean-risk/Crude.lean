import Theory
import CheapBank

namespace Periodic.Crude
noncomputable section
open Setup Grid Shell Assemble Quartic Bank Theory
set_option maxHeartbeats 1500000
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k j : ℕ} {D R eps : ℝ}
  {p d : Data}

theorem cap (ha : ∀ i ∈ s, 0 ≤ a i) (l : ι → ℝ) (k j : ℕ) :
    0 ≤ Taper.bank s a l k j ∧
      Taper.bank s a l k j ≤ 3/32 * Hat.profile s a l j := by
  unfold Taper.bank Hat.profile
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_nonneg fun i hi => (Taper.height_box (ha i hi) (l i) k j).1,
    Finset.sum_le_sum ?_⟩
  intro i hi
  exact (Taper.height_box (ha i hi) (l i) k j).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (mul_nonneg (ha i hi) (Real.exp_nonneg _)) (Taper.cut_mem _).2) (by norm_num))

theorem line {F : ℝ → ℝ} {u v T : ℝ} (hf : Continuous F)
    (hu : 0 ≤ u) (hu' : u ≤ T) (hv : 0 ≤ v) (hv' : v ≤ T) :
    Local.normCell F u v ≤ Local.normCell F 0 0 + T := by
  have h : Local.normCell F u v ≤ ∫ t in (0:ℝ)..1, |F t| + T := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hf.add (Local.line_cont u v)).abs.intervalIntegrable _ _)
      ((hf.abs.add continuous_const).intervalIntegrable _ _)
    intro t ht
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    have nw := sub_nonneg.mpr ht.2
    unfold Local.line
    rw [abs_of_nonneg (add_nonneg (mul_nonneg nw hu) (mul_nonneg ht.1 hv))]
    linarith only [mul_le_mul_of_nonneg_left hu' nw,mul_le_mul_of_nonneg_left hv' ht.1]
  rw [intervalIntegral.integral_add (hf.abs.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h
  rw [Local.zero_line]
  exact h

theorem shape (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (k j : ℕ) (x y : ℝ) :
    Link.integral (Hat.profile s a l) j (x + Taper.bank s a l k j)
      (y + Taper.bank s a l k (j+1)) ≤
      Link.integral (Hat.recent s a l k) j x y + 7/32 * Hat.profile s a l j := by
  let f := Hat.profile s a l
  let g := Hat.recent s a l k
  have hf := kernel (Hat.profile_cont s a l) j x y
  have hg := kernel (Hat.recent_cont s a l k) j x y
  have e : Local.normCell (fun t => K f j x y t - K g j x y t) 0 0 ≤ f j / 8 := by
    apply Local.fast hf hg
    · exact (Physical.values _ _ _).1.trans (Physical.values _ _ _).1.symm
    · exact (Physical.values _ _ _).2.trans (Physical.values _ _ _).2.symm
    intro t ht
    have hp := positive ha l (j+t)
    have ht' : (j:ℝ) ≤ j+t := le_add_of_nonneg_right ht.1.le
    have hc := Taper.cut_mem (((j:ℝ)+t-4*k)/k)
    unfold Physical.cells Hat.recent
    rw [show ∀ x c : ℝ, x-(1-c)*x = c*x by intros;ring]
    rw [abs_of_nonneg (mul_nonneg hc.1 hp)]
    exact (mul_le_of_le_one_left hp hc.2).trans (falling ha hl ht')
  have m := (le_abs_self _).trans ((Local.perturb hf.cont hg.cont 0 0).trans e)
  have a' := cap ha l k j
  have b' := cap ha l k (j+1)
  have v := b'.2.trans (mul_le_mul_of_nonneg_left
    (falling ha hl (Nat.cast_le.mpr (Nat.le_succ j))) (by norm_num))
  have w := line hf.cont a'.1 a'.2 b'.1 v
  rw [represent _ _ x y,represent (Hat.recent s a l k) _ x y,
    sub_self,sub_self,add_sub_cancel_left,add_sub_cancel_left]
  unfold f at m
  linarith only [w,m]

theorem assembly (hk : 1 ≤ k) (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (u : Problems p d k D R) (hm : Match s a l α p d k) (hw : 0 ≤ d.width)
    (hf : d.cell = Link.integral (Hat.profile s a l))
    (hg : p.cell = Link.integral (Hat.recent s a l k)) (x : Path) (hx : Summable x)
    (hp : Summable (row p x)) (hd : Summable (row d (build s a l k x))) :
    trueCost d (build s a l k x) D ≤ trueCost p x D + 7/32 * total s a l := by
  let y := build s a l k x
  have hy : Summable y := hx.add (Taper.bank_bound s a l ha hl
    (α:=α) (by norm_num [α]) (by norm_num [α]) hk).1
  have hv := contribution hm ha hk x
  have hg0 := width_shift u.width u.same hv (u.moments x hx).1 (u.moments y hy).2
  have pen (j : ℕ) : penalty d y j ≤ penalty p x j := by
    unfold penalty
    rw [← u.same]
    exact mul_le_mul_of_nonneg_left (Exhaustion.loss_mono (hv j)) hw
  have z : row d y 0 ≤ row p x 0 := by
    refine add_le_add ?_ (pen 0)
    have p0 : y 0 = x 0 := by simp [y,build,Taper.bank_zero s a l ha hk (by omega : 0 ≤ 4*k)]
    have p1 : y 1 = x 1 := by simp [y,build,Taper.bank_zero s a l ha hk (by omega : 1 ≤ 4*k)]
    rw [u.cells _ (by omega : 0 < 4*k),p0,show 0+1=1 by rfl,p1]
  have hi : ∀ j : ℕ, row d y (j+1) ≤ row p x (j+1) + 7/32 * Hat.profile s a l ((j:ℝ)+1) := by
    intro j
    have h : d.cell (j+1) (y (j+1)) (y (j+1+1)) ≤
        p.cell (j+1) (x (j+1)) (x (j+1+1)) + 7/32 * Hat.profile s a l ((j:ℝ)+1) := by
      rw [hf,hg,show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by norm_num]
      exact shape ha hl k (j+1) (x (j+1)) (x (j+1+1))
    unfold row
    linarith only [h,pen (j+1)]
  have hs := CheapBank.shifts s a l hl
  have g := (shift hd 1).tsum_le_tsum hi ((shift hp 1).add (hs.summable.mul_left (7/32)))
  rw [(shift hp 1).tsum_add (hs.summable.mul_left (7/32)),tsum_mul_left,hs.tsum_eq] at g
  have cmp : cost d y ≤ cost p x + 7/32*total s a l := by
    unfold cost
    rw [hd.tsum_eq_zero_add,hp.tsum_eq_zero_add]
    unfold total
    exact (add_le_add z g).trans_eq (add_assoc _ _ _).symm
  unfold y at cmp
  linarith only [cmp,hg0]

theorem coarse_constant {k : ℕ} (hcut : k < 27300000) :
    24*(k:ℝ)^4 ≤ upper (1/256) 257 (reserve α (3352*L+M)) := by
  have hb : (k:ℝ) ≤ 27300000 := by exact_mod_cast hcut.le
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg k) hb 4)
    (by norm_num : (0:ℝ) ≤ 24)
  apply h.trans
  norm_num [upper,localization,reserve,α,L,M,m,Taper.constant]

theorem absorb {k : ℕ} (hk : 1 ≤ k) (hcut : k < 27300000) (hR : 0 ≤ R) (he : 0 ≤ eps) :
    24*R + eps ≤ upper (1/256) 257 (reserve α (3352*L+M)) * (R/(k:ℝ)^4 + eps) := by
  have hkp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have C := coarse_constant hcut
  have h4 : (1:ℝ) ≤ (k:ℝ)^4 := one_le_pow₀ hkp
  have h := (show 0 < (k:ℝ)^4 by linarith)
  rw [mul_add]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right C (div_nonneg hR h.le))
    exact le_of_eq (by field_simp)
  · exact le_mul_of_one_le_left he (by linarith only [C,h4])

theorem coarse (hk : 1 ≤ k) (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (g : Link.Window s a l (book ha hl true hk D) (book ha hl false hk D) k α D R)
    (x : Path) (hx : admits (5*k) x) (hex : trueCost (book ha hl true hk D) x D ≤ g.base + eps) :
    0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      29/3*R + eps := by
  let u := Link.recover ha hl hk g
  have hm : Match s a l α (book ha hl true hk D) (book ha hl false hk D) k := by
    refine ⟨g.ref,g.ref',?_⟩
    intro j
    rw [g.hats,g.hats']
    exact Hat.split_hats s a l hk j
  have hx' := Exhaustion.finite hx
  have hy : Summable (build s a l k x) := hx'.add
    (Taper.bank_bound s a l ha hl (α:=α) (by norm_num [α]) (by norm_num [α]) hk).1
  have hp := sums ha hl true hk D x hx'
  have hd := sums ha hl false hk D _ hy
  have hc := assembly hk ha hl u hm g.full.width g.cells g.cells' x hx' hp hd
  have ht : Summable (Realization.coeff s a l k x) := Link.taps hy (Hat.total_mass s a l hl).summable
  rw [← Link.identify g ht hd]
  constructor
  · apply sub_nonneg.mpr
    apply trial_lower u hy
    rw [build,Taper.bank_zero s a l ha hk (by omega : 0 ≤ 4*k),add_zero,hx.1]
  · have hb := (CheapBank.cheap_profile ha hl g.witness g.trial g.scale).2.1
    linarith only [hb,g.scale,hc,hex]

theorem small (hk : 1 ≤ k) (hcut : k < 27300000) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hl : ∀ i ∈ s, 0 < l i)
    (g : Link.Window s a l (book ha hl true hk D) (book ha hl false hk D) k α D R)
    (x : Path) (hx : admits (5*k) x) (he : 0 ≤ eps)
    (hex : trueCost (book ha hl true hk D) x D ≤ g.base + eps) :
    0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      upper (1/256) 257 (reserve α (3352*L+M)) * (R/(k:ℝ)^4 + eps) := by
  obtain ⟨h₁,h₂⟩ := coarse hk ha hl g x hx hex
  exact ⟨h₁,h₂.trans ((by linarith only [g.pos] : 29/3*R + eps ≤ 24*R + eps).trans
    (absorb hk hcut g.pos.le he))⟩

#print axioms cap
#print axioms line
#print axioms shape
#print axioms assembly
#print axioms coarse_constant
#print axioms absorb
#print axioms coarse
#print axioms small
end
end Periodic.Crude
