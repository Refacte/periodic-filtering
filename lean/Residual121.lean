import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

open Metric NNReal
namespace Filter121.Residual

variable {E : Type*} [MetricSpace E] [CompleteSpace E]

theorem localize (f : E → E) (a : E) (r : ℝ) (q : ℝ≥0)
    (hr : 0 ≤ r) (hq : q < 1)
    (hl : ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r,
       dist (f x) (f y) ≤ q * dist x y)
    (hc : dist a (f a) ≤ (1 - (q : ℝ)) * r) :
    ∃ z ∈ closedBall a r, f z = z ∧
      (∀ w ∈ closedBall a r, f w = w → w = z) ∧
      ∀ x ∈ closedBall a r, dist x z ≤ dist x (f x) / (1 - (q : ℝ)) := by
  have ha : a ∈ closedBall a r := mem_closedBall_self hr
  have hs : Set.MapsTo f (closedBall a r) (closedBall a r) := by
    intro x hx
    rw [mem_closedBall]
    have hp := mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) q.coe_nonneg
    have h := hl x hx a ha
    rw [dist_comm a] at hc
    linarith [dist_triangle (f x) (f a) a]
  let g := Set.MapsTo.restrict f _ _ hs
  have hg : ContractingWith q g := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul ?_⟩
    exact fun x y => hl x x.property y y.property
  letI : Nonempty ↥(closedBall a r) := ⟨⟨a, ha⟩⟩
  letI : CompleteSpace ↥(closedBall a r) := isClosed_closedBall.isComplete.completeSpace_coe
  let z := ContractingWith.fixedPoint g hg
  have hz : g z = z := hg.fixedPoint_isFixedPt
  refine ⟨↑z, z.property, congrArg Subtype.val hz, ?_, ?_⟩
  · intro w hw h
    have hf : g ⟨w,hw⟩ = ⟨w,hw⟩ := Subtype.ext h
    exact congrArg Subtype.val (hg.fixedPoint_unique' hf hz)
  · intro x hx
    exact hg.dist_fixedPoint_le ⟨x,hx⟩

#print axioms localize
end Filter121.Residual
