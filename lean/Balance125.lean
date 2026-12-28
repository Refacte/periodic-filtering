import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid

open Finset
namespace Filter125.Balance

theorem root {ι : Type*} (I : Finset ι) (g c : ι → ℝ) (w : ℝ)
    (hw : 0 < w) (hc : ∀ i ∈ I, 0 ≤ c i) :
    ∃ t : ℝ, 0 ≤ t ∧ w*t = ∑ i ∈ I, c i * max (g i-t) 0 := by
  let B := ∑ i ∈ I, |g i|
  have hb : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  let F : ℝ → ℝ := fun t => w*t - ∑ i ∈ I, c i * max (g i-t) 0
  have h₁ : F 0 ≤ 0 := by
    unfold F
    rw [mul_zero, sub_nonpos]
    exact sum_nonneg fun i hi => mul_nonneg (hc i hi) (le_max_right _ _)
  have h₂ : 0 ≤ F B := by
    have h : (∑ i ∈ I, c i * max (g i-B) 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hl : |g i| ≤ B := single_le_sum (f := fun j => |g j|) (fun _ _ => abs_nonneg _) hi
      rw [max_eq_right (by linarith [le_abs_self (g i)] : g i-B ≤ 0),mul_zero]
    unfold F
    rw [h,sub_zero]
    exact mul_nonneg hw.le hb
  have cont : Continuous F := by
    unfold F
    fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb cont.continuousOn (show 0 ∈ Set.Icc (F 0) (F B) from ⟨h₁,h₂⟩)
  exact ⟨t,ht.1,sub_eq_zero.mp he⟩

#print axioms root
end Filter125.Balance
