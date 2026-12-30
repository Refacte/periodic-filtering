import DividedKernel
import DividedFactor
import Mathlib.Data.Finset.Prod
namespace Periodic.DividedWeights
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedColumn Periodic.DividedKernel

def box (m : ℕ) : Finset Index := ((range m) ×ˢ (range m)).filter (fun a => wt a < m)
def rad (r : ℝ) (a : Index) := r^wt a

theorem inside {a : Index} {m : ℕ} : a ∈ box m ↔ wt a < m := by
  simp only [box, mem_filter, mem_product, mem_range, wt]
  omega

theorem closure {a : Index} {m : ℕ} (ha : a ∈ box m) {t : ℕ} (ht : 2*m ≤ t)
    (k : ℕ) (hk : k < a.1) (h : ℕ) (hh : h ≤ k+1) : dest a (k+1) h ∈ box t := by
  rw [inside, degree hk hh]
  rw [inside] at ha
  unfold wt at *
  omega

theorem radiant {a : Index} {r : ℝ} {k : ℕ} (hk : k < a.1) :
    entry a.1 (k+1) r ((r^2+r^2)/2) * (r^2)^a.2 =
    ((a.1.choose (k+1) : ℝ)/((k+1:ℕ)+1:ℝ) * r^(k+1))*rad r a := by
  unfold entry rad wt
  rw [show (r^2+r^2)/2=r^2 by ring, ← pow_mul, ←pow_mul,
    show 2*(k+1)=(k+1)+(k+1) by omega, pow_add r (k+1) (k+1)]
  conv_rhs => rw [← Nat.sub_add_cancel (show k+1 ≤ a.1 from hk)]
  simp only [Nat.sub_add_cancel (show k+1 ≤ a.1 from hk)]
  rw [pow_add r a.1]
  conv_rhs => arg 2; arg 1; rw [← Nat.sub_add_cancel (show k+1 ≤ a.1 from hk), pow_add]
  ring

theorem distortion {m t : ℕ} {r : ℝ} (hr : 0 ≤ r) (hm : m*r ≤ (1:ℝ)) (ht : 2*m ≤ t)
    (a : Index) (ha : a ∈ box m) :
    ∑ b ∈ box t, K a b * rad r b ≤ (3/4)*rad r a := by
  have hi : a.1 ≤ m := by
    rw [inside, wt] at ha
    omega
  rw [evaluate a _ _ (closure ha ht)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (DividedFactor.column_sum hi hr hm)
    (show 0 ≤ rad r a by unfold rad; positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  rw [← radiant (mem_range.mp hk)]
  exact le_of_eq (mass _ _ _)

#print axioms inside
#print axioms closure
#print axioms radiant
#print axioms distortion
end
end Periodic.DividedWeights
