import GridTangent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
namespace Periodic.GridMinimum
noncomputable section
open Set
set_option maxHeartbeats 1200000
variable {f g h : ℝ → ℝ} {a b x y : ℝ}

theorem monotone (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc a b, 0 ≤ g t) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hf z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [(hf z (interior_subset hz)).deriv]; exact hg z (interior_subset hz))

theorem minimum (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Icc a b, 0 ≤ h t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h0 : g x = 0) :
    f x ≤ f y := by
  have hm := monotone hg hh
  rcases le_total x y with hxy|hyx
  · have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hn := monotone (fun t ht => hf t (hs ht)) (fun t ht => by
      rw [← h0]
      exact hm hx (hs ht) ht.1)
    exact hn (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  · have hs : Icc y x ⊆ Icc a b := Icc_subset_Icc hy.1 hx.2
    have hn := monotone (fun t ht => (hf t (hs ht)).neg) (fun t ht => by
      rw [neg_nonneg,← h0]
      exact hm (hs ht) hx ht.2)
    exact neg_le_neg_iff.mp (hn (left_mem_Icc.mpr hyx) (right_mem_Icc.mpr hyx) hyx)

theorem bound (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Icc a b, -1/32 ≤ h t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    -(y-x)^2/64 ≤ f y-f x-g x*(y-x) := by
  let F := fun t => f t + (t-x)^2/64 - g x*(t-x)
  let G := fun t => g t + (t-x)/32 - g x
  have hF : ∀ t ∈ Icc a b, HasDerivAt F (G t) t := by
    intro t ht
    have h₁ : HasDerivAt (fun u => u-x) 1 t := (hasDerivAt_id' t).sub_const x
    dsimp [F,G]
    convert ((hf t ht).add ((h₁.pow 2).div_const 64)).sub (h₁.const_mul (g x)) using 1
    ring
  have hG : ∀ t ∈ Icc a b, HasDerivAt G (h t+1/32) t := by
    intro t ht
    have h₁ : HasDerivAt (fun u => u-x) 1 t := (hasDerivAt_id' t).sub_const x
    exact ((hg t ht).add (h₁.div_const 32)).sub_const (g x)
  have e := minimum hF hG (fun t ht => by linarith [hh t ht]) hx hy (by simp [G])
  dsimp [F] at e
  linarith only [e]

theorem tangent (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Icc a b, |h t| ≤ 1/32)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f y-f x-g x*(y-x)| ≤ (y-x)^2/64 := by
  have l := bound hf hg (fun t ht => by linarith [(abs_le.mp (hh t ht)).1]) hx hy
  have u := bound (fun t ht => (hf t ht).neg) (fun t ht => (hg t ht).neg)
    (fun t ht => by linarith [(abs_le.mp (hh t ht)).2]) hx hy
  simp only [Pi.neg_apply] at u
  apply abs_le.mpr
  constructor <;> linarith only [l,u]

#print axioms monotone
#print axioms minimum
#print axioms bound
#print axioms tangent
end
end Periodic.GridMinimum
