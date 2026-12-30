import RecordLimit
import Growth
import Radius
import AffineLeft
namespace Periodic.Model
noncomputable section
open Horizon Set MeasureTheory
set_option maxHeartbeats 1800000
variable {p f g : ℝ → ℝ} {A : ℝ}

/-- The article's signal class. Values at negative lags and derivatives there are unconstrained. -/
def signal (f : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ x ∈ Ici (0:ℝ), HasDerivWithinAt f (v x) (Ici 0) x) ∧
    LipschitzOnWith 1 v (Ici 0)

theorem restrict (hf : Differentiable ℝ f) (hl : LipschitzWith 1 (deriv f)) : signal f :=
  ⟨deriv f,fun x _ => (hf x).hasDerivAt.hasDerivWithinAt,hl.lipschitzOnWith⟩

theorem prolong (hf : signal f) (p : ℝ → ℝ) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ LipschitzWith 1 (deriv g) ∧
      (∀ j : ℕ, g j = f j) ∧ target p g = target p f := by
  obtain ⟨v,h,hv⟩ := hf
  obtain ⟨g,hg,hl,e⟩ := AffineLeft.extend h hv
  refine ⟨g,hg,hl,fun j => e _ (mem_Ici.mpr (Nat.cast_nonneg j)),?_⟩
  unfold target
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp
  rw [e x (mem_Ici.mpr (mem_Ioi.mp hx).le)]

theorem cancel (hf : Differentiable ℝ f) (hl : LipschitzWith 1 (deriv f))
    (hg : Differentiable ℝ g) (hk : LipschitzWith 1 (deriv g))
    (hc : ∀ j : ℕ, |f j - g j| ≤ 2*A) :
    Bowl.admissible (2*A) (fun t => (f t - g t)/2-A) := by
  have h (x : ℝ) : HasDerivAt (fun t => (f t - g t)/2-A)
      ((deriv f x - deriv g x)/2) x :=
    (((hf x).hasDerivAt.sub (hg x).hasDerivAt).div_const 2).sub_const _
  refine ⟨fun x => (h x).differentiableAt,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [(h x).deriv,(h y).deriv]
    have a := hl.dist_le_mul x y
    have b := hk.dist_le_mul x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at a b ⊢
    obtain ⟨a₁,a₂⟩ := abs_le.mp a
    obtain ⟨b₁,b₂⟩ := abs_le.mp b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro j
    obtain ⟨a,b⟩ := abs_le.mp (hc j)
    constructor <;> linarith

theorem indistinguishable (hp : Density p) (hn : (∫ x in Ioi (0:ℝ), p x) = 1)
    (hi : ∀ u : ℝ → ℝ, Differentiable ℝ u → LipschitzWith 1 (deriv u) →
      IntegrableOn (fun x => u x * p x) (Ioi 0))
    (hf : signal f) (hg : signal g) (hc : ∀ j : ℕ, |f j - g j| ≤ 2*A) :
    target p f - target p g ≤ 2*(A+value p (2*A)) := by
  obtain ⟨u,hu,hl,ef,v⟩ := prolong hf p
  obtain ⟨w,hw,hk,eg,r⟩ := prolong hg p
  have a := cancel (A:=A) hu hl hw hk (fun j => by rw [ef j,eg j]; exact hc j)
  have b := below hp a
  rw [← v, ← r]
  unfold target at b ⊢
  have H := hi u hu hl
  have J := hi w hw hk
  have e : (fun t => ((u t - w t)/2-A)*p t) =
      (fun t => (1/2:ℝ)*(u t*p t-w t*p t)-A*p t) := by ext;ring
  have hj : IntegrableOn (fun t => u t*p t - w t*p t) (Ioi 0) := H.sub J
  rw [e,integral_sub (hj.const_mul (1/2:ℝ)) (hp.finite.const_mul A),
    integral_const_mul,integral_const_mul,integral_sub H J,hn] at b
  linarith

theorem symmetric (hp : Density p) (hn : (∫ x in Ioi (0:ℝ), p x) = 1)
    (ha : 0 ≤ A) (v : ℝ) (hv : v < A+value p (2*A)) :
    ∃ f g, signal f ∧ signal g ∧ (∀ j : ℕ, |f j| ≤ A) ∧ (∀ j : ℕ, |g j| ≤ A) ∧
      2*v ≤ target p f - target p g := by
  obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := exists_lt_of_lt_csSup (nonempty (show 0 ≤ 2*A by positivity) p)
    (show v-A < value p (2*A) by linarith)
  let f := fun t => u t + A
  have h (x : ℝ) : HasDerivAt f (deriv u x) x := (hu.1 x).hasDerivAt.add_const A
  have hl : LipschitzWith 1 (deriv f) := by
    rw [show deriv f = deriv u from funext fun x => (h x).deriv]
    exact hu.2.1
  have hd : Differentiable ℝ f := fun x => (h x).differentiableAt
  have hl' : LipschitzWith 1 (deriv (-f)) := by
    rw [show deriv (-f) = -deriv f from funext fun x => deriv.neg];exact hl.neg
  have hb (j : ℕ) : |f j| ≤ A := by
    obtain ⟨b,c⟩ := hu.2.2 j
    unfold f
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨f,-f,restrict hd hl,restrict hd.neg hl',hb,fun j => by simpa using hb j,?_⟩
  have e : target p f = target p u + A := by
    unfold target f
    simp only [add_mul]
    rw [integral_add (Horizon.finite hp hu) (hp.finite.const_mul A),integral_const_mul,hn,mul_one]
  have r : target p (-f) = -target p f := by
    simp only [target,Pi.neg_apply,neg_mul,integral_neg]
  rw [r,e]
  linarith

theorem optimal (hp : Density p) (hn : (∫ x in Ioi (0:ℝ), p x) = 1)
    (hi : ∀ u : ℝ → ℝ, Differentiable ℝ u → LipschitzWith 1 (deriv u) →
      IntegrableOn (fun x => u x * p x) (Ioi 0)) (ha : 0 ≤ A) :
    IsLeast {v | Radius.bounds signal (target p) A v} (A + value p (2*A)) :=
  Radius.minimax (fun _ _ => indistinguishable hp hn hi) (symmetric hp hn ha)

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

/-- Least worst-case error among all maps of all noisy unit samples. -/
theorem recovery (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hA : 0 ≤ A) :
    IsLeast {v | Radius.bounds signal (target (Hat.profile s a l)) A v}
      (A + Objective.optimum (Hat.profile s a l) Infimum.full (2*A)) := by
  rw [← RecordLimit.identify ha hl hn (by positivity : 0 ≤ 2*A)]
  exact optimal (bank ha hl hn) (Balance.one hl hn) (fun _ => Growth.finite ha hl) hA

#print axioms restrict
#print axioms prolong
#print axioms cancel
#print axioms indistinguishable
#print axioms symmetric
#print axioms optimal
#print axioms recovery
end
end Periodic.Model
