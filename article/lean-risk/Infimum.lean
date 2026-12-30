import Trial
import Direct
import ChordCost
namespace Periodic.Infimum
noncomputable section
open Grid Theory Bank Setup Scale Quartic Assemble
set_option maxHeartbeats 2000000

def values (d : Data) (F : Path → Prop) : Set ℝ := {t | ∃ x, F x ∧ cost d x = t}
def full (x : Path) := Summable x ∧ x 0 = 0
def opt (d : Data) := sInf (values d full)
def cut (p : Data) (k : ℕ) := sInf (values p (admits (5*k)))

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k : ℕ} {D eps : ℝ}
variable {d : Data} {F : Path → Prop}

theorem zero (d : Data) (h : F (fun _ => 0)) : (values d F).Nonempty :=
  ⟨_,_,h,rfl⟩

theorem bound (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (b : Bool) (hk : 1 ≤ k) (hD : 0 ≤ D) (F : Path → Prop) :
    BddBelow (values (book ha hl b hk D) F) := by
  refine ⟨0,?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact tsum_nonneg (row_nonneg ha hl b hk hD x)

theorem scale_bound (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hk : 1 ≤ k) (hD : 0 ≤ D) :
    total s a l ≤ 32 * opt (book ha hl false hk D) := by
  have h : full (fun _ => 0) := ⟨summable_zero,rfl⟩
  rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ)<32)]
  apply le_csInf (zero _ h)
  rintro _ ⟨x,hx,rfl⟩
  linarith only [scale ha hl hk hD hx.1]

theorem cheap (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hk : 1 ≤ k) (hD : 0 ≤ D) :
    cut (book ha hl true hk D) k ≤ 17 * opt (book ha hl false hk D) := by
  have h : full (fun _ => 0) := ⟨summable_zero,rfl⟩
  rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ)<17)]
  apply le_csInf (zero _ h)
  rintro _ ⟨x,hx,rfl⟩
  have h0 : admits (5*k) (fun _ => 0) := ⟨rfl,fun _ _ => rfl⟩
  have v := (csInf_le (bound ha hl true hk hD (admits (5*k)))
    ⟨_,h0,rfl⟩).trans (Trial.trial ha hl hk hD hx.1 hx.2)
  exact (div_le_iff₀ (by norm_num)).mpr (v.trans_eq (mul_comm _ _))

theorem near {R : ℝ} (hk : 1 ≤ k) (hR : 0 < R) (hr : R = opt d) :
    ∃ x, Summable x ∧ x 0 = 0 ∧ cost d x ≤ R + R/(k:ℝ)^4 := by
  have hv : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have h : full (fun _ => 0) := ⟨summable_zero,rfl⟩
  have he : sInf (values d full) < R + R/(k:ℝ)^4 := by
    change opt d < _
    rw [← hr]
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨_,⟨x,hx,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt (zero d h) he
  exact ⟨x,hx.1,hx.2,hlt.le⟩

theorem positive_scale (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (h : ∃ i ∈ s, 0 < a i) : 0 < total s a l := by
  obtain ⟨i,hi,hp⟩ := h
  refine Finset.sum_pos' (fun j hj => div_nonneg (ha j hj)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hl j hj).le))) ?_
  exact ⟨i,hi,div_pos hp (sub_pos.mpr (Real.one_lt_exp_iff.mpr (hl i hi)))⟩

theorem constant : upper (1/256) 257 (reserve α (3352*L+M)) =
    16426902868879469541382521330826864370 := by
  norm_num [upper,localization,reserve,α,L,M,m,Taper.constant]

theorem supply (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (h : ∃ i ∈ s, 0 < a i) (hk : 1 ≤ k) (hD : 0 ≤ D) :
    ∃ u : Problems (book ha hl true hk D) (book ha hl false hk D) k D
        (opt (book ha hl false hk D)), u.base = cut (book ha hl true hk D) k := by
  have hs := scale_bound ha hl hk hD
  have hr : 0 < opt (book ha hl false hk D) := by linarith only [hs,positive_scale ha hl h]
  obtain ⟨gp⟩ := ChordCost.chord hk ha hl hD hs true
  obtain ⟨gd⟩ := ChordCost.chord hk ha hl hD hs false
  have hm := Direct.records hk ha hl D
  refine ⟨⟨hr.le,min_le_left _ _,rfl,_,cheap ha hl hk hD,?_,?_,?_,near hk hr rfl,
    ?_,?_,?_,?_,gp,gd⟩,rfl⟩
  · exact fun v hv => csInf_le (bound ha hl true hk hD _) ⟨v,hv,rfl⟩
  · intro i hi
    have h' : 1 ≤ ((i:ℝ)-4*k)/k := by
      have hv : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
      have hi' : 5*(k:ℝ) ≤ i := by exact_mod_cast hi
      rw [le_div_iff₀ hv]
      linarith
    rw [hm.recent,Taper.after h',sub_self,zero_mul]
  · exact fun v hv h0 => csInf_le (bound ha hl false hk hD _) ⟨v,⟨hv,h0⟩,rfl⟩
  · intro v hv
    exact ⟨Link.taps hv (hats_sum s a l hl true hk),Link.taps hv (hats_sum s a l hl false hk)⟩
  · intro j hj
    change Link.integral (prof s a l false k) j = _
    rw [Direct.all_poles]
    exact Link.early s a l hk hj
  · intro j hj
    rw [hm.hats,Taper.bankHats_zero s a l hk hj,add_zero]
  · intro j
    rw [hm.recent]
    exact mul_le_of_le_one_left ((book ha hl false hk D).nonneg j)
      (sub_le_self _ (Taper.cut_mem _).1)

/-- All integer budgets and any finite nonzero positive bank.
Both optima are defined as greatest lower bounds at the clipped width.
The prefix and assembled objectives in the comparison use true width. -/
theorem capped (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (h : ∃ i ∈ s, 0 < a i) (hk : 1 ≤ k) (hD : 0 ≤ D)
    (x : Path) (hx : admits (5*k) x) (he : 0 ≤ eps)
    (hv : trueCost (book ha hl true hk D) x D ≤ cut (book ha hl true hk D) k + eps) :
    let R := opt (book ha hl false hk D)
    0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      16426902868879469541382521330826864370 * (R/(k:ℝ)^4 + eps) := by
  obtain ⟨u,hu⟩ := supply ha hl h hk hD
  rw [← hu] at hv
  rw [← constant]
  exact Direct.combined hk ha hl hD u (scale_bound ha hl hk hD) x hx he hv

#print axioms zero
#print axioms bound
#print axioms scale_bound
#print axioms cheap
#print axioms near
#print axioms positive_scale
#print axioms constant
#print axioms supply
#print axioms capped
end
end Periodic.Infimum
