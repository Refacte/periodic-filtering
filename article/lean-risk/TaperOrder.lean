import TaperFull
import OrderRule
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Periodic.TaperOrder
noncomputable section
open Horizon Set
set_option maxHeartbeats 1800000
variable {p : ℝ → ℝ} {D A : ℝ} {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

theorem convex (ha : ∀ i ∈ s, 0 ≤ a i) (l : ι → ℝ) :
    ConvexOn ℝ (Ici 0) (Hat.profile s a l) := by
  refine ⟨convex_Ici _,?_⟩
  intro x _ y _ u v hu hv he
  simp only [Hat.profile,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := convexOn_exp.2 (mem_univ (-(l i*x))) (mem_univ (-(l i*y))) hu hv he
  simp only [smul_eq_mul] at h
  rw [show -(l i*(u*x+v*y)) = u * -(l i*x)+ v * -(l i*y) by ring]
  linarith only [mul_le_mul_of_nonneg_left h (ha i hi)]

theorem clipped (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hd : 0 ≤ D) :
    value (Hat.profile s a l) D = value (Hat.profile s a l) (min D (3/2000)) :=
  TaperFull.clipping (Horizon.bank ha hl hn)
    (fun _ _ _ _ h => Theory.falling ha hl h) (convex ha l) hd

theorem kernel (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hd : 0 ≤ D) :
    Objective.optimum (Hat.profile s a l) Infimum.full D =
      Objective.optimum (Hat.profile s a l) Infimum.full (min D (3/2000)) := by
  rw [← RecordLimit.identify ha hl hn hd,
    ← RecordLimit.identify ha hl hn (le_min hd (by norm_num : (0:ℝ) ≤ 3/2000))]
  exact clipped ha hl hn hd

/-- The monotonicity requirement has zero extra minimax price at every
noise amplitude A ≥ 3/4000. Both minima are attained. -/
theorem common (hp : Anchor.Normal p) (hm : AntitoneOn p (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) p) (hA : 3/4000 ≤ A) :
    IsLeast (OrderRule.possible p A) (A + value p (3/2000)) ∧
      IsLeast {v | Radius.bounds Model.signal (target p) A v} (A + value p (3/2000)) := by
  have ha : 0 ≤ A := by linarith
  have h₁ := OrderRule.minimax hp ha
  have h₂ := Model.optimal hp.toDensity hp.one hp.all ha
  rw [TaperFull.clipping hp.toDensity hm hc (by norm_num : (0:ℝ) ≤ 1/16),
    min_eq_right (by norm_num : (3/2000:ℝ) ≤ 1/16)] at h₁
  rw [TaperFull.clipping hp.toDensity hm hc (by linarith : 0 ≤ 2*A),
    min_eq_right (by linarith : 3/2000 ≤ 2*A)] at h₂
  exact ⟨h₁,h₂⟩

theorem bank (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hA : 3/4000 ≤ A) :
    let p := Hat.profile s a l
    let V := A + Objective.optimum p Infimum.full (3/2000)
    IsLeast (OrderRule.possible p A) V ∧ IsLeast {v | Radius.bounds Model.signal (target p) A v} V := by
  dsimp only
  rw [← RecordLimit.identify ha hl hn (by norm_num : (0:ℝ) ≤ 3/2000)]
  exact common (Anchor.bank ha hl hn) (fun _ _ _ _ h => Theory.falling ha hl h) (convex ha l) hA

#print axioms convex
#print axioms clipped
#print axioms kernel
#print axioms common
#print axioms bank
end
end Periodic.TaperOrder
