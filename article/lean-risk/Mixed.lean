import OrderRule
namespace Periodic.Mixed
noncomputable section
open Horizon Grid Model Anchor Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {p f g : ℝ → ℝ} {A V : ℝ} {K : ℕ} {y z : Path} {S : Set ℕ} {R : Path → ℝ}

def feasible (S : Set ℕ) (A : ℝ) (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ LipschitzWith 1 (deriv f) ∧
  (∀ j : ℕ, f j ≤ 0) ∧ ∀ j : ℕ, j ∉ S → -(2*A) ≤ f j

def outputs (p : ℝ → ℝ) (S : Set ℕ) (A : ℝ) : Set ℝ :=
  {v | ∃ f, feasible S A f ∧ target p f = v}

def best (p : ℝ → ℝ) (S : Set ℕ) (A : ℝ) := sSup (outputs p S A)
def respects (S : Set ℕ) (R : Path → ℝ) :=
  ∀ y z : Path, y ≤ z → (∀ j ∉ S, y j = z j) → R y ≤ R z

theorem zero (hA : 0 ≤ A) (p : ℝ → ℝ) (S : Set ℕ) : 0 ∈ outputs p S A := by
  refine ⟨fun _ => 0,⟨differentiable_const _,?_,fun _ => le_rfl,fun _ _ => by linarith⟩,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp
  · simp [target]

theorem upper (hp : Normal p) (hf : feasible S A f) : target p f ≤ best p S A := by
  refine le_csSup (s:=outputs p S A) ⟨value p (1/16),?_⟩ ⟨f,hf,rfl⟩
  rintro _ ⟨g,hg,rfl⟩
  exact OrderRule.unilateral hp hg.1 hg.2.1 hg.2.2.1

theorem ordered (hp : Normal p) (hf : signal f) (hg : signal g)
    (hc : ∀ j : ℕ, f j - g j ≤ 2*A) (he : ∀ j : ℕ, j ∉ S → -(2*A) ≤ f j - g j) :
    target p f - target p g ≤ 2*(A+best p S A) := by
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
  have b := upper (S:=S) (A:=A) (f:=q) hp
    ⟨fun x => (h x).differentiableAt,hq,
      fun j => by unfold q; rw [ef j,eg j]; linarith [hc j],
      fun j hj => by unfold q; rw [ef j,eg j]; linarith [he j hj]⟩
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

theorem pair (hp : Normal p) (hA : 0 ≤ A) (hR : Reversal.valid p A R V)
    (hg : feasible S A g) :
    Reversal.low g A ≤ -(Reversal.low g A) ∧ (∀ j ∉ S, Reversal.low g A j = 0) ∧
    2*(A + target p g - V) ≤ R (Reversal.low g A) - R (-(Reversal.low g A)) := by
  let f := fun t => g t + A
  have h (x : ℝ) : HasDerivAt f (deriv g x) x := (hg.1 x).hasDerivAt.add_const A
  have hl : LipschitzWith 1 (deriv f) := by
    rw [show deriv f = deriv g from funext fun x => (h x).deriv]
    exact hg.2.1
  have hdf : Differentiable ℝ f := fun x => (h x).differentiableAt
  have hl' : LipschitzWith 1 (deriv (-f)) := by
    rw [show deriv (-f) = -deriv f from funext fun x => deriv.neg];exact hl.neg
  have u : ∀ j, |Reversal.low g A j - f j| ≤ A := by
    intro j
    unfold Reversal.low f
    rw [abs_le]
    rcases le_total (g j+2*A) 0 with h|h
    · rw [min_eq_left h]
      constructor <;> linarith
    · rw [min_eq_right h]
      constructor <;> linarith [hg.2.2.1 j]
  have v : ∀ j : ℕ, |(-(Reversal.low g A)) j - (-f) j| ≤ A := by
    intro j
    simp only [Pi.neg_apply,neg_sub_neg,abs_sub_comm (f j)]
    exact u j
  have e : target p f = target p g + A := by
    unfold target f
    simp only [add_mul]
    rw [integral_add (hp.all g hg.1 hg.2.1) (hp.finite.const_mul A),integral_const_mul,hp.one,mul_one]
  have r : target p (-f) = -target p f := by
    simp only [target,Pi.neg_apply,neg_mul,integral_neg]
  have a := (abs_le.mp (Reversal.apply_data hR (restrict hdf hl) u)).1
  have b := (abs_le.mp (Reversal.apply_data hR (restrict hdf.neg hl') v)).2
  refine ⟨fun j => ?_,fun j hj => ?_,by linarith⟩
  · exact (min_le_right _ _).trans (neg_nonneg.mpr (min_le_right _ _))
  · exact min_eq_right (by linarith [hg.2.2.2 j hj])

#print axioms zero
#print axioms upper
#print axioms ordered
#print axioms pair
end
end Periodic.Mixed
