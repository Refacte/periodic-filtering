import FiniteDual
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace Periodic.Balance
noncomputable section
open MeasureTheory Set
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}
set_option maxHeartbeats 1200000

theorem strict (ha : ∀ i ∈ s, 0 ≤ a i) (hn : (∑ i ∈ s, a i/l i) = 1) (x : ℝ) :
    0 < Hat.profile s a l x := by
  obtain ⟨i,hi,ht⟩ := Certified.nontrivial_bank ha hn
  exact Finset.sum_pos' (fun j hj => mul_nonneg (ha j hj) (Real.exp_pos _).le)
    ⟨i,hi,mul_pos ht (Real.exp_pos _)⟩

theorem single {c q : ℝ} (hq : 0 < q) (x : ℝ) :
    IntegrableOn (fun y => c * Real.exp (-(q*y))) (Ioi x) := by
  simpa only [neg_mul] using (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) x).const_mul c

theorem finite (hl : ∀ i ∈ s, 0 < l i) (a : ι → ℝ) (x : ℝ) :
    IntegrableOn (Hat.profile s a l) (Ioi x) := by
  exact integrable_finset_sum s (f:=fun i y => a i * Real.exp (-(l i*y)))
    (fun i hi => single (hl i hi) x)

theorem tail (hl : ∀ i ∈ s, 0 < l i) (a : ι → ℝ) (x : ℝ) :
    (∫ y in Ioi x, Hat.profile s a l y) = ∑ i ∈ s, (a i/l i)*Real.exp (-(l i*x)) := by
  unfold Hat.profile
  rw [integral_finset_sum s (f:=fun i y => a i * Real.exp (-(l i*y)))
    (fun i hi => single (hl i hi) x)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul]
  simp only [← neg_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr (hl i hi))]
  ring

theorem one (hl : ∀ i ∈ s, 0 < l i) (hn : (∑ i ∈ s, a i/l i) = 1) :
    (∫ y in Ioi (0:ℝ), Hat.profile s a l y) = 1 := by
  simpa using (tail hl a 0).trans (by simpa using hn)

#print axioms strict
#print axioms single
#print axioms finite
#print axioms tail
#print axioms one
end
end Periodic.Balance
