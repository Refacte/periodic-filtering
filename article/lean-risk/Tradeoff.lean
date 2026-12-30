import OrderRule

namespace Periodic.Tradeoff
noncomputable section
open Horizon Grid Model Anchor Set MeasureTheory
set_option maxHeartbeats 1900000
variable {p f g : ℝ → ℝ} {A d V L δ : ℝ} {K : ℕ} {y z : Path} {R : Path → ℝ}
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

/-- Rate of downward change along order-preserving perturbations on
the whole data space. No boundedness condition on either sequence. -/
def defect (R : Path → ℝ) (L : ℝ) : Prop :=
  ∀ (y z : Path) (t : ℝ), 0 ≤ t → y ≤ z → (∀ j, z j ≤ y j + t) → R y - R z ≤ L*t

def feasible (p : ℝ → ℝ) (A L : ℝ) : Set ℝ :=
  {V | ∃ R : Path → ℝ, defect R L ∧ Reversal.valid p A R V}

def levels (p : ℝ → ℝ) (A L : ℝ) : Set ℝ :=
  {v | ∃ d, 2*A ≤ d ∧ value p d - (d-2*A)*L = v}

def price (p : ℝ → ℝ) (A L : ℝ) := A + sSup (levels p A L)

theorem nonempty (p : ℝ → ℝ) (A L : ℝ) : (levels p A L).Nonempty :=
  ⟨_,2*A,le_rfl,rfl⟩

theorem bounded (hp : Normal p) (hA : 0 ≤ A) (hL : 0 ≤ L) :
    BddAbove (levels p A L) := by
  refine ⟨value p (1/16),?_⟩
  rintro _ ⟨w,hw,rfl⟩
  apply le_trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hw) hL))
  apply csSup_le (Horizon.nonempty (by linarith : 0 ≤ w) p)
  rintro _ ⟨u,hu,rfl⟩
  exact OrderRule.unilateral hp hu.1 hu.2.1 (fun j => (hu.2.2 j).2)

theorem level (hp : Normal p) (hA : 0 ≤ A) (hL : 0 ≤ L) (hd : 2*A ≤ d) :
    A + value p d ≤ price p A L + (d-2*A)*L := by
  have h := le_csSup (bounded hp hA hL) (show value p d - (d-2*A)*L ∈ levels p A L
    from ⟨d,hd,rfl⟩)
  unfold price
  linarith

theorem lower (hp : Normal p) (hA : 0 ≤ A) (hr : defect R L)
    (hv : Reversal.valid p A R V) : price p A L ≤ V := by
  unfold price
  apply le_sub_iff_add_le'.mp
  apply csSup_le (nonempty p A L)
  rintro _ ⟨w,hw,rfl⟩
  have h := Reversal.secant hp.toDensity hp.one hA hw hv (L:=L) (by
    intro u hu
    have hu' : u ≤ -u := fun i => (hu i).2.trans (neg_nonneg.mpr (hu i).2)
    have hz : ∀ i, (-u) i ≤ u i + 2*(w-2*A) := by
      intro i
      simp only [Pi.neg_apply]
      linarith [(hu i).1]
    exact (hr _ _ _ (by linarith) hu' hz).trans_eq (by ring))
  linarith

theorem collapse (hp : Normal p) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hf : signal f) (hg : signal g) (hd : 0 ≤ δ)
    (hc : ∀ j : ℕ, -(2*A)-δ ≤ f j - g j ∧ f j - g j ≤ 2*A) :
    target p f - target p g ≤ 2 * price p A L + L*δ := by
  obtain ⟨u,hu,hl,ef,v⟩ := prolong hf p
  obtain ⟨w,hw,hk,eg,r⟩ := prolong hg p
  let q := fun t => (u t - w t)/2-A
  have h (x : ℝ) : HasDerivAt q ((deriv u x - deriv w x)/2) x :=
    (((hu x).hasDerivAt.sub (hw x).hasDerivAt).div_const 2).sub_const _
  have hq : LipschitzWith 1 (deriv q) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [(h x).deriv,(h y).deriv]
    have a := hl.dist_le_mul x y
    have b := hk.dist_le_mul x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at a b ⊢
    obtain ⟨a₁,a₂⟩ := abs_le.mp a
    obtain ⟨b₁,b₂⟩ := abs_le.mp b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he : Bowl.admissible (2*A+δ/2) q := by
    refine ⟨fun t => (h t).differentiableAt,hq,?_⟩
    intro j
    unfold q
    rw [ef j,eg j]
    exact ⟨by linarith [(hc j).1],by linarith [(hc j).2]⟩
  have b := below hp.toDensity he
  rw [← v, ← r]
  unfold target at b ⊢
  have H := hp.all u hu hl
  have J := hp.all w hw hk
  have e : (fun t => q t*p t) =
      (fun t => (1/2:ℝ)*(u t*p t-w t*p t)-A*p t) := by ext;unfold q;ring
  have hj : IntegrableOn (fun t => u t*p t - w t*p t) (Ioi 0) := H.sub J
  rw [e,integral_sub (hj.const_mul (1/2:ℝ)) (hp.finite.const_mul A),
    integral_const_mul,integral_const_mul,integral_sub H J,hp.one] at b
  linarith [level hp hA hL (d:=2*A+δ/2) (by linarith)]

def options (p : ℝ → ℝ) (K : ℕ) (A L : ℝ) (y : Path) : Set ℝ :=
  {r | r ≤ OrderRule.floorAt p K A (price p A L) y ∨
    ∃ (f : ℝ → ℝ) (δ : ℝ), signal f ∧ 0 ≤ δ ∧
      (∀ i : ℕ, y i - A - δ ≤ f i ∧ f i ≤ y i + A) ∧
      target p f - price p A L - L*δ = r}

def rule (p : ℝ → ℝ) (K : ℕ) (A L : ℝ) (y : Path) := sSup (options p K A L y)

theorem inhabited (p : ℝ → ℝ) (K : ℕ) (A L : ℝ) (y : Path) :
    (options p K A L y).Nonempty := ⟨_,Or.inl le_rfl⟩

theorem upper (hp : Normal p) (hk : mean p ≤ K) (A : ℝ) (hL : 0 ≤ L) (y : Path) :
    BddAbove (options p K A L y) := by
  obtain ⟨m,hm⟩ := OrderRule.bounded hp hk A (price p A L) y
  refine ⟨m,?_⟩
  rintro _ (h|⟨u,t,hu,ht,hc,rfl⟩)
  · exact hm (Or.inl h)
  · apply le_trans (sub_le_self _ (mul_nonneg hL ht))
    exact hm (Or.inr ⟨u,hu,fun j => (hc j).2,rfl⟩)

theorem controlled (hp : Normal p) (hk : mean p ≤ K) (A : ℝ) (hL : 0 ≤ L) :
    defect (rule p K A L) L := by
  intro y z t ht hy hz
  apply sub_le_iff_le_add'.mpr
  apply csSup_le (inhabited p K A L y)
  have hb := upper hp hk A hL z
  rintro _ (h|⟨u,v,hu,hv,hc,rfl⟩)
  · have e := le_csSup hb (show OrderRule.floorAt p K A (price p A L) z ∈ options p K A L z
      from Or.inl le_rfl)
    have H : OrderRule.floorAt p K A (price p A L) y ≤
        OrderRule.floorAt p K A (price p A L) z := by
      unfold OrderRule.floorAt
      linarith [min_le_min (hy 0) (hy K)]
    exact (h.trans H).trans (e.trans (le_add_of_nonneg_right (mul_nonneg hL ht)))
  · have e : target p u - price p A L - L*(v+t) ∈ options p K A L z := by
      refine Or.inr ⟨u,v+t,hu,add_nonneg hv ht,?_,rfl⟩
      intro i
      exact ⟨by linarith [hz i,(hc i).1],by linarith [hy i,(hc i).2]⟩
    unfold rule
    linarith [le_csSup hb e]

theorem guarantee (hp : Normal p) (hk : mean p ≤ K) (hA : 0 ≤ A) (hL : 0 ≤ L) :
    Reversal.valid p A (rule p K A L) (price p A L) := by
  intro f hf e he
  let y : Path := fun j => f j + e j
  have h : target p f - price p A L ∈ options p K A L y := by
    refine Or.inr ⟨f,0,hf,le_rfl,?_,by ring⟩
    intro j
    unfold y
    exact ⟨by linarith [(abs_le.mp (he j)).2],by linarith [(abs_le.mp (he j)).1]⟩
  have hl := le_csSup (upper hp hk A hL y) h
  have hu : sSup (options p K A L y) ≤ target p f + price p A L := by
    apply csSup_le (inhabited p K A L y)
    rintro _ (hc|⟨g,t,hg,ht,hb,rfl⟩)
    · exact hc.trans (OrderRule.floor_le hp hk hf
        (fun j => add_le_add le_rfl (abs_le.mp (he j)).2) _)
    · have eq : ∀ j : ℕ, -(2*A)-t ≤ g j - f j ∧ g j - f j ≤ 2*A := by
        intro j
        have h' := hb j
        unfold y at h'
        exact ⟨by linarith [h'.1,(abs_le.mp (he j)).1],
          by linarith [h'.2,(abs_le.mp (he j)).2]⟩
      linarith [collapse hp hA hL hg hf ht eq]
  change |sSup (options p K A L y) - target p f| ≤ price p A L
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Complete minimax tradeoff for arbitrary observation maps. The rule is
defined on every sequence. Attainment is by the envelope, with no linearity claim. -/
theorem minimax (hp : Normal p) (hA : 0 ≤ A) (hL : 0 ≤ L) :
    IsLeast (feasible p A L) (price p A L) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (mean p)
  refine ⟨⟨_,controlled hp hk.le A hL,guarantee hp hk.le hA hL⟩,?_⟩
  rintro v ⟨r,hr,hv⟩
  exact lower hp hA hr hv

theorem exact (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hA : 0 ≤ A) (hL : 0 ≤ L) :
    IsLeast (feasible (Hat.profile s a l) A L) (price (Hat.profile s a l) A L) :=
  minimax (Anchor.bank ha hl hn) hA hL

theorem zero (hp : Normal p) (hA : 0 ≤ A) :
    price p A 0 = A + value p (1/16) := by
  apply le_antisymm
  · exact add_le_add le_rfl (csSup_le (nonempty p A 0)
      (fun _ hx => by
        obtain ⟨d,hd,rfl⟩ := hx
        rw [mul_zero,sub_zero]
        apply csSup_le (Horizon.nonempty (by linarith : 0 ≤ d) p)
        rintro _ ⟨u,hu,rfl⟩
        exact OrderRule.unilateral hp hu.1 hu.2.1 (fun j => (hu.2.2 j).2)))
  · have h := level hp hA (le_refl 0) (le_max_left (2*A) (1/16))
    rw [RecordLimit.clipped hp.toDensity (le_trans (by norm_num : (0:ℝ) ≤ 1/16)
      (le_max_right _ _)),min_eq_right (le_max_right _ _),mul_zero,add_zero] at h
    exact h

theorem equality (hp : Normal p) (hA : 0 ≤ A) (hL : 0 ≤ L) :
    price p A L = A + value p (2*A) ↔
      ∀ d, 2*A ≤ d → value p d - value p (2*A) ≤ (d-2*A)*L := by
  constructor
  · intro h d hd
    linarith [level hp hA hL hd]
  · intro h
    apply le_antisymm
    · unfold price
      refine add_le_add le_rfl (csSup_le (nonempty p A L) ?_)
      rintro _ ⟨d,hd,rfl⟩
      linarith [h d hd]
    · simpa using level hp hA hL (le_refl (2*A))

theorem lower_gap (hp : Normal p) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hd : 2*A ≤ d) {c : ℝ} (hs : (d-2*A)*c ≤ value p d - value p (2*A)) :
    (d-2*A)*(c-L) ≤ price p A L - (A + value p (2*A)) := by
  linarith [level hp hA hL hd]

#print axioms nonempty
#print axioms bounded
#print axioms level
#print axioms lower
#print axioms collapse
#print axioms inhabited
#print axioms upper
#print axioms controlled
#print axioms guarantee
#print axioms minimax
#print axioms exact
#print axioms zero
#print axioms equality
#print axioms lower_gap
end
end Periodic.Tradeoff

