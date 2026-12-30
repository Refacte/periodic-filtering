import Anchor

namespace Periodic.OrderRule
noncomputable section
open Horizon Grid Model Anchor Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1800000

variable {p f g : ℝ → ℝ} {A V : ℝ} {K : ℕ} {y z : Path}
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

/-- Finite clipping prices any signal constrained only from above on the grid.
Its lower bound may depend on the finite record. -/
theorem unilateral (hp : Normal p) (hf : Differentiable ℝ f)
    (hl : LipschitzWith 1 (deriv f)) (hu : ∀ j : ℕ, f j ≤ 0) :
    target p f ≤ value p (1/16) := by
  have hi := intervalIntegral_tendsto_integral_Ioi 0 (hp.all f hf hl)
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine le_of_tendsto_of_tendsto hi
    (RecordLimit.converges hp.toDensity (by norm_num : (0:ℝ) ≤ 1/16)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let d : ℝ := 1/16 + ∑ j ∈ Finset.range (n+1), |f (j:ℝ)|
  have he : 1/16 ≤ d := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hd : 0 ≤ d := le_trans (by norm_num : (0:ℝ) ≤ 1/16) he
  have hm : FiniteDual.feasible n d f := by
    refine ⟨hf,hl,?_⟩
    intro j hj
    have h : |f j| ≤ ∑ i ∈ Finset.range (n+1), |f (i:ℝ)| :=
      Finset.single_le_sum (f:=fun i : ℕ => |f (i:ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
    refine ⟨?_,hu j⟩
    unfold d
    linarith [neg_le_abs (f j)]
  have h := GapTransfer.lower hp.toDensity hd hn hm
  rw [FiniteDual.clipping hn hp.cont (fun t ht => hp.pos t ht.1) hd,min_eq_right he] at h
  exact h

/-- The order-sensitive counterpart of pairwise indistinguishability. -/
theorem ordered (hp : Normal p) (hf : signal f) (hg : signal g)
    (hc : ∀ j : ℕ, f j - g j ≤ 2*A) :
    target p f - target p g ≤ 2*(A+value p (1/16)) := by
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
  have b := unilateral hp (fun x => (h x).differentiableAt) hq
    (fun j => by unfold q; rw [ef j,eg j];linarith [hc j])
  rw [← v, ← r]
  unfold target at b ⊢
  have H := hp.all u hu hl
  have J := hp.all w hw hk
  have e : (fun t => q t*p t) =
      (fun t => (1/2:ℝ)*(u t*p t-w t*p t)-A*p t) := by ext;unfold q;ring
  have hj : IntegrableOn (fun t => u t*p t - w t*p t) (Ioi 0) := H.sub J
  rw [e,integral_sub (hj.const_mul (1/2:ℝ)) (hp.finite.const_mul A),
    integral_const_mul,integral_const_mul,integral_sub H J,hp.one] at b
  linarith

def floorAt (p : ℝ → ℝ) (K : ℕ) (A V : ℝ) (y : Path) :=
  min (y 0) (y K) - A - (K:ℝ)^2 - moment p + V

def options (p : ℝ → ℝ) (K : ℕ) (A V : ℝ) (y : Path) : Set ℝ :=
  {t | t ≤ floorAt p K A V y ∨ ∃ f, signal f ∧ (∀ j : ℕ, f j ≤ y j + A) ∧ target p f - V = t}

def rule (p : ℝ → ℝ) (K : ℕ) (A V : ℝ) (y : Path) :=
  sSup (options p K A V y)

theorem inhabited (p : ℝ → ℝ) (K : ℕ) (A V : ℝ) (y : Path) :
    (options p K A V y).Nonempty := ⟨_,Or.inl le_rfl⟩

theorem bounded (hp : Normal p) (hk : mean p ≤ K) (A V : ℝ) (y : Path) :
    BddAbove (options p K A V y) := by
  refine ⟨max (floorAt p K A V y) (max (y 0) (y K)+A+(K:ℝ)^2+moment p-V),?_⟩
  rintro _ (h|⟨u,hu,hc,rfl⟩)
  · exact le_max_of_le_left h
  · apply le_max_of_le_right
    apply sub_le_sub_right
    have e := hc 0
    rw [Nat.cast_zero] at e
    exact two hp hk hu (e.trans (add_le_add (le_max_left _ _) le_rfl))
      ((hc K).trans (add_le_add (le_max_right _ _) le_rfl))

theorem monotone (hp : Normal p) (hk : mean p ≤ K) (A V : ℝ) :
    Monotone (rule p K A V) := by
  intro y z h
  apply csSup_le_csSup (bounded hp hk A V z) (inhabited p K A V y)
  rintro _ (hc|⟨f,hf,hb,rfl⟩)
  · apply Or.inl
    refine hc.trans ?_
    unfold floorAt
    have e := min_le_min (h 0) (h K)
    linarith
  · exact Or.inr ⟨f,hf,fun i => (hb i).trans (add_le_add (h i) le_rfl),rfl⟩

theorem negative (hf : signal f) : signal (-f) := by
  obtain ⟨v,hv,hl⟩ := hf
  refine ⟨-v,fun t ht => (hv t ht).neg,?_⟩
  exact hl.neg

theorem floor_le (hp : Normal p) (hk : mean p ≤ K) (hf : signal f)
    (hy : ∀ j : ℕ, y j ≤ f j + A) (V : ℝ) : floorAt p K A V y ≤ target p f + V := by
  have h₀ := hy 0
  rw [Nat.cast_zero] at h₀
  have h := two hp hk (negative hf) (B:=A-min (y 0) (y K))
    (by simp only [Pi.neg_apply];linarith [min_le_left (y 0) (y K)])
    (by simp only [Pi.neg_apply];linarith [min_le_right (y 0) (y K),hy K])
  have e : target p (-f) = -target p f := by
    simp only [target,Pi.neg_apply,neg_mul,integral_neg]
  unfold floorAt
  linarith

theorem guarantee (hp : Normal p) (hk : mean p ≤ K) (A : ℝ) :
    Reversal.valid p A (rule p K A (A + value p (1/16))) (A + value p (1/16)) := by
  intro f hf e he
  let y : Path := fun j => f j + e j
  let V := A + value p (1/16)
  have h : target p f - V ∈ options p K A V y := by
    refine Or.inr ⟨f,hf,?_,rfl⟩
    intro i
    unfold y
    linarith [(abs_le.mp (he i)).1]
  have hl := le_csSup (bounded hp hk A V y) h
  have hu : sSup (options p K A V y) ≤ target p f + V := by
    apply csSup_le (inhabited p K A V y)
    rintro _ (hc|⟨g,hg,hb,rfl⟩)
    · exact hc.trans (floor_le hp hk hf (fun j => add_le_add le_rfl (abs_le.mp (he j)).2) V)
    · have eq : ∀ i : ℕ, g i - f i ≤ 2*A := by
        intro i
        have h' := hb i
        unfold y at h'
        linarith [(abs_le.mp (he i)).2]
      have hv := ordered hp hg hf eq
      unfold V
      linarith
  change |sSup (options p K A V y) - target p f| ≤ V
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def possible (p : ℝ → ℝ) (A : ℝ) : Set ℝ :=
  {v | ∃ R : Path → ℝ, Monotone R ∧ Reversal.valid p A R v}

/-- Exact minimax price under coordinatewise monotonicity on all sequences,
including inconsistent data. The signal class remains one-sided at the origin. -/
theorem minimax (hp : Normal p) (hA : 0 ≤ A) :
    IsLeast (possible p A) (A + value p (1/16)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (mean p)
  refine ⟨⟨_,monotone hp hm.le A _,guarantee hp hm.le A⟩,?_⟩
  rintro v ⟨R,hR,hv⟩
  have h := Reversal.monotone hp.toDensity hp.one hA
    (le_max_left (2*A) (1/16)) hv hR
  rw [RecordLimit.clipped hp.toDensity (le_trans (by norm_num : (0:ℝ) ≤ 1/16)
    (le_max_right _ _)),min_eq_right (le_max_right _ _)] at h
  exact h

theorem exact (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hA : 0 ≤ A) :
    IsLeast (possible (Hat.profile s a l) A)
      (A + Objective.optimum (Hat.profile s a l) Infimum.full (1/16)) := by
  rw [← RecordLimit.identify ha hl hn (by norm_num : (0:ℝ) ≤ 1/16)]
  exact minimax (Anchor.bank ha hl hn) hA

#print axioms unilateral
#print axioms ordered
#print axioms inhabited
#print axioms bounded
#print axioms monotone
#print axioms negative
#print axioms floor_le
#print axioms guarantee
#print axioms minimax
#print axioms exact
end
end Periodic.OrderRule

