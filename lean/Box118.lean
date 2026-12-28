import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Filter118.Box
open Set
theorem cover (f : ℝ → ℝ) (a : ℝ)
    (ha : 58000 ≤ a) (hc : ContinuousOn f (Icc (-1) 1))
    (he : ∀ x ∈ Icc (-1 : ℝ) 1, |f x - a*x| ≤ 7001)
    (u : ℝ) (hu : |u| ≤ 50000) :
    ∃ x ∈ Icc (-1 : ℝ) 1, f x = u := by
  have hl := (abs_le.mp (he (-1) (by constructor <;> norm_num))).2
  have hr := (abs_le.mp (he 1 (by constructor <;> norm_num))).1
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  exact intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hc
    (show u ∈ Icc (f (-1)) (f 1) from ⟨by linarith, by linarith⟩)

theorem rectangle (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (a : ℝ)
    (ha : 58000 ≤ a) (hc : ContinuousOn f (Icc (-1) 1))
    (hd : ∀ x ∈ Icc (-1 : ℝ) 1, ContinuousOn (g x) (Icc (-1) 1))
    (he : ∀ x ∈ Icc (-1 : ℝ) 1, |f x - a*x| ≤ 7001)
    (hk : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, |g x y - a*y| ≤ 7001)
    (u v : ℝ) (hu : |u| ≤ 50000) (hv : |v| ≤ 50000) :
    ∃ x ∈ Icc (-1 : ℝ) 1, ∃ y ∈ Icc (-1 : ℝ) 1, f x = u ∧ g x y = v := by
  obtain ⟨x,hx,h1⟩ := cover f a ha hc he u hu
  obtain ⟨y,hy,h2⟩ := cover (g x) a ha (hd x hx) (hk x hx) v hv
  exact ⟨x,hx,y,hy,h1,h2⟩

#print axioms cover
#print axioms rectangle
end Filter118.Box
