import Infimum
namespace Periodic.Objective
noncomputable section
open Grid Theory Bank Setup Scale Quartic Assemble Infimum
set_option maxHeartbeats 2000000

def J (f : ℝ → ℝ) (x : Path) (D : ℝ) :=
  (∑' j, Link.integral f j (x j) (x (j+1))) +
    D * Risk.penalty (Moments.weights (Hat.hat f) x)

def optimum (f : ℝ → ℝ) (F : Path → Prop) (D : ℝ) :=
  sInf {y : ℝ | ∃ x, F x ∧ J f x D = y}

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k : ℕ} {D : ℝ}

theorem actual (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (b : Bool) (hk : 1 ≤ k) (D w : ℝ) (x : Path) (hx : Summable x) :
    trueCost (book ha hl b hk D) x w = J (prof s a l b k) x w := by
  let d := book ha hl b hk D
  have hr := sums ha hl b hk D _ hx
  have hb : Summable (Moments.weights d.hats x) :=
    Link.taps hx (hats_sum s a l hl b hk)
  have hh := (Risk.summable_loss hb).mul_left d.width
  have hc : Summable (fun j => d.cell j (x j) (x (j+1))) := by
    exact (hr.sub hh).congr (fun j => by simp [row,penalty,d])
  exact Conclusion.objective d _ _ hc hb

theorem translate (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (b : Bool) (hk : 1 ≤ k) (D : ℝ) {F : Path → Prop} (hf : ∀ x, F x → Summable x) :
    optimum (prof s a l b k) F (min D (1/8)) = sInf (values (book ha hl b hk D) F) := by
  unfold optimum values
  congr 1
  ext y
  simp only [Set.mem_setOf_eq]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  rw [← actual ha hl b hk D _ x (hf x hx),trueCost,
      show (book ha hl b hk D).width = min D (1/8) from rfl,sub_self,zero_mul,add_zero]

theorem lower (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hk : 1 ≤ k) (hD : 0 ≤ D) (x : Path) (hx : admits (5*k) x) :
    opt (book ha hl false hk D) ≤ optimum (Hat.profile s a l) full D ∧
    optimum (Hat.profile s a l) full D ≤ Link.risk s a l k x D := by
  let d := book ha hl false hk D
  let U := {y : ℝ | ∃ z, full z ∧ J (Hat.profile s a l) z D = y}
  have hv := Exhaustion.finite hx
  have hm : full (build s a l k x) := by
    refine ⟨hv.add (Taper.bank_bound s a l ha hl (α:=α)
      (by norm_num [α]) (by norm_num [α]) hk).1,?_⟩
    rw [build,Taper.bank_zero s a l ha hk (by omega : 0 ≤ 4*k),add_zero,hx.1]
  have hr : Link.risk s a l k x D ∈ U := by
    refine ⟨_,hm,?_⟩
    rw [← Direct.all_poles s a l k,← actual ha hl false hk D D _ hm.1,
      Direct.identify hk ha hl x hv D]
  have bd : opt d ∈ lowerBounds U := by
    rintro _ ⟨v,hv,rfl⟩
    rw [← Direct.all_poles s a l k,← actual ha hl false hk D D _ hv.1,trueCost]
    have he : opt d ≤ cost d v := csInf_le (bound ha hl false hk hD full) ⟨_,hv,rfl⟩
    exact he.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (tsum_nonneg fun _ => (Risk.loss_bounds _).1)))
  exact ⟨le_csInf ⟨_,hr⟩ (fun _ hy => bd hy),csInf_le ⟨_,bd⟩ hr⟩

theorem excess (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hk : 1 ≤ k) (hD : 0 ≤ D) (x : Path) (hx : admits (5*k) x) :
    cut (book ha hl true hk D) k ≤ J (Hat.recent s a l k) x D := by
  have he : cut (book ha hl true hk D) k ≤ cost (book ha hl true hk D) x :=
    csInf_le (bound ha hl true hk hD (admits (5*k))) ⟨_,hx,rfl⟩
  change _ ≤ J (prof s a l true k) x D
  rw [← actual ha hl true hk D D _ (Exhaustion.finite hx),trueCost]
  exact he.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
    (tsum_nonneg fun _ => (Risk.loss_bounds _).1)))

/-- No abstract local, summation or variational hypotheses. Only the
prefix comparator needs clipping. The full comparator is at true width. -/
theorem estimate (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (h : ∃ i ∈ s, 0 < a i) (hk : 1 ≤ k) (hD : 0 ≤ D)
    (x : Path) (hx : admits (5*k) x) :
    let R := optimum (Hat.profile s a l) full D
    let f := Hat.recent s a l k
    let e := J f x D - optimum f (admits (5*k)) (min D (1/8))
    0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      16426902868879469541382521330826864370 * (R/(k:ℝ)^4 + e) := by
  have hc : optimum (Hat.recent s a l k) (admits (5*k)) (min D (1/8)) =
      cut (book ha hl true hk D) k :=
    translate ha hl true hk D (fun _ hg => Exhaustion.finite hg)
  have he := sub_nonneg.mpr (excess ha hl hk hD x hx)
  have hv : trueCost (book ha hl true hk D) x D ≤ cut (book ha hl true hk D) k +
      (J (Hat.recent s a l k) x D - cut (book ha hl true hk D) k) := by
    rw [actual ha hl true hk D D _ (Exhaustion.finite hx),add_sub_cancel]
    exact le_rfl
  have hi := (Infimum.capped ha hl h hk hD x hx he hv).2
  obtain ⟨hb,hu⟩ := lower ha hl hk hD x hx
  dsimp only
  rw [hc]
  refine ⟨sub_nonneg.mpr hu,(sub_le_sub_left hb _).trans (hi.trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right hb
    (by positivity)) _) (by norm_num)

theorem true_width (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (h : ∃ i ∈ s, 0 < a i) (hk : 1 ≤ k) (hD : 0 ≤ D)
    (x : Path) (hx : admits (5*k) x)
    (hc : optimum (Hat.recent s a l k) (admits (5*k)) (min D (1/8)) =
      optimum (Hat.recent s a l k) (admits (5*k)) D) :
    let R := optimum (Hat.profile s a l) full D
    let f := Hat.recent s a l k
    let e := J f x D - optimum f (admits (5*k)) D
    0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      16426902868879469541382521330826864370 * (R/(k:ℝ)^4 + e) := by
  have h0 := estimate ha hl h hk hD x hx
  dsimp only at h0
  rw [hc] at h0
  exact h0

#print axioms actual
#print axioms translate
#print axioms lower
#print axioms excess
#print axioms estimate
#print axioms true_width
end
end Periodic.Objective
