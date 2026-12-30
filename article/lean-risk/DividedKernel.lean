import DividedSlot
namespace Periodic.DividedKernel
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedColumn

/-- Contribution from one source column to one target slot. -/
def K (a b : Index) := ∑ k ∈ range a.1, ∑ h ∈ range (k+2),
  if b = dest a (k+1) h then coeff a (k+1) h else 0

theorem positive (a b : Index) : 0 ≤ K a b := by
  refine sum_nonneg (fun k _ => sum_nonneg (fun h _ => ?_))
  split
  · exact nonneg _ _ _
  · exact le_rfl

theorem triangular (a b : Index) (hab : wt b ≤ wt a) : K a b = 0 := by
  refine sum_eq_zero (fun k hk => sum_eq_zero (fun h hh => if_neg ?_))
  intro he
  have hd := degree (a:=a) (s:=k+1) (h:=h) (mem_range.mp hk) (by
    have := mem_range.mp hh
    omega)
  rw [he,hd] at hab
  omega

theorem evaluate (a : Index) (S : Finset Index) (f : Index → ℝ)
    (closed : ∀ k < a.1, ∀ h ≤ k+1, dest a (k+1) h ∈ S) :
    ∑ b ∈ S, K a b * f b =
    ∑ k ∈ range a.1, ∑ h ∈ range (k+2), coeff a (k+1) h * f (dest a (k+1) h) := by
  simp only [K, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  have hd := closed k (mem_range.mp hk) h (by have := mem_range.mp hh; omega)
  simp [ite_mul, hd]

theorem evaluate_power (a : Index) (S : Finset Index) (x v : ℝ)
    (closed : ∀ k < a.1, ∀ h ≤ k+1, dest a (k+1) h ∈ S) :
    ∑ b ∈ S, K a b * power b x v =
    ∑ k ∈ range a.1, entry a.1 (k+1) x ((x^2+v)/2) * v^a.2 := by
  rw [evaluate a S (fun b => power b x v) closed]
  exact sum_congr rfl (fun k _ => DividedSlot.split _ _ _ _)

#print axioms positive
#print axioms triangular
#print axioms evaluate
#print axioms evaluate_power
end
end Periodic.DividedKernel
