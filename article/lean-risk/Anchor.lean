import Reversal

namespace Periodic.Anchor
noncomputable section
open Horizon Grid Set MeasureTheory
set_option maxHeartbeats 1800000
variable {f p : ℝ → ℝ} {A : ℝ} {K : ℕ}
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

structure Normal (p : ℝ → ℝ) : Prop extends Density p where
  one : (∫ t in Ioi (0:ℝ), p t) = 1
  all : ∀ f : ℝ → ℝ, Differentiable ℝ f → LipschitzWith 1 (deriv f) →
    IntegrableOn (fun t => f t * p t) (Ioi 0)

theorem bank (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) : Normal (Hat.profile s a l) :=
  ⟨Horizon.bank ha hl hn,Balance.one hl hn,fun _ => Growth.finite ha hl⟩

def mean (p : ℝ → ℝ) := ∫ t in Ioi (0:ℝ), t*p t
def moment (p : ℝ → ℝ) := ∫ t in Ioi (0:ℝ), t^2*p t

theorem integrable (hp : Normal p) :
    IntegrableOn (fun t => t*p t) (Ioi 0) ∧ IntegrableOn (fun t => t^2*p t) (Ioi 0) := by
  have h (t : ℝ) : HasDerivAt (fun x : ℝ => x^2/2) t t := by
    convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
    ring
  have hu : LipschitzWith 1 (deriv fun x : ℝ => x^2/2) := by
    rw [show (deriv fun x : ℝ => x^2/2) = id from funext fun t => (h t).deriv]
    exact LipschitzWith.id
  have he := hp.all _ (fun t => (h t).differentiableAt) hu
  refine ⟨hp.all _ differentiable_id ?_,?_⟩
  · rw [deriv_id'']
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp
  · have eq : (fun t => t^2*p t) = fun t => 2*(t^2/2*p t) := by ext; ring
    rw [eq]
    exact he.const_mul _

theorem positive (hp : Normal p) : 0 ≤ mean p :=
  setIntegral_nonneg measurableSet_Ioi (fun _ ht => mul_nonneg
    (mem_Ioi.mp ht).le (hp.pos _ ht).le)

theorem remainder (hf : Differentiable ℝ f) (hv : LipschitzWith 1 (deriv f))
    {x : ℝ} (hx : 0 ≤ x) : |f x - (f 0 + deriv f 0 * x)| ≤ x^2 := by
  let g := fun x => f x - (f 0 + deriv f 0 * x)
  have h (t : ℝ) : HasDerivAt g (deriv f t - deriv f 0) t := by
    simpa only [mul_one] using (hf t).hasDerivAt.sub
      (((hasDerivAt_id' t).const_mul (deriv f 0)).const_add (f 0))
  have h' : LipschitzWith 1 (deriv g) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [(h x).deriv,(h y).deriv,dist_sub_right]
    exact hv.dist_le_mul _ _
  have e := Growth.quadratic (fun t => (h t).differentiableAt) h' hx
  rw [(h 0).deriv] at e
  simpa [g] using e

theorem major (hp : Normal p) (hf : Differentiable ℝ f) (hv : LipschitzWith 1 (deriv f)) :
    target p f ≤ f 0 + deriv f 0 * mean p + moment p := by
  obtain ⟨h₁,h₂⟩ := integrable hp
  have h₀ := hp.toDensity.finite.const_mul (f 0)
  have h₁' := h₁.const_mul (deriv f 0)
  have hj : IntegrableOn (fun t => f 0 * p t + deriv f 0 * (t*p t)) (Ioi 0) := h₀.add h₁'
  have h : target p f ≤ ∫ t in Ioi (0:ℝ),
      (f 0 * p t + deriv f 0 * (t*p t)) + t^2*p t := by
    apply setIntegral_mono_on (hp.all f hf hv) (hj.add h₂) measurableSet_Ioi
    intro t ht
    apply le_trans (mul_le_mul_of_nonneg_right
      (sub_le_iff_le_add.mp (abs_le.mp (remainder hf hv (mem_Ioi.mp ht).le)).2) (hp.pos _ ht).le)
    exact le_of_eq (by simp only [Pi.add_apply]; ring)
  unfold mean moment
  rw [integral_add hj h₂,integral_add h₀ h₁',
    integral_const_mul,integral_const_mul,hp.one,mul_one] at h
  exact h

/-- The two knots supply a finite majorant for a one-sided envelope
on the entire observation space, even for inconsistent sequences. -/
theorem two (hp : Normal p) (hk : mean p ≤ K) (hf : Model.signal f)
    {B : ℝ} (h0 : f 0 ≤ B) (hK : f K ≤ B) :
    target p f ≤ B + (K:ℝ)^2 + moment p := by
  obtain ⟨g,hg,hl,e,et⟩ := Model.prolong hf p
  have h₀ : g 0 ≤ B := by simpa using (e 0).trans_le (by simpa using h0 : f (↑(0:ℕ)) ≤ B)
  have h₁ := (e K).trans_le hK
  rw [← et]
  apply (major hp hg hl).trans
  apply add_le_add_left
  rcases le_total (deriv g 0) 0 with h|h
  · linarith [mul_nonpos_of_nonpos_of_nonneg h (positive hp),sq_nonneg (K:ℝ)]
  · have hu := (abs_le.mp (remainder hg hl (Nat.cast_nonneg K))).1
    linarith [mul_le_mul_of_nonneg_left hk h]

#print axioms bank
#print axioms integrable
#print axioms positive
#print axioms remainder
#print axioms major
#print axioms two
end
end Periodic.Anchor

