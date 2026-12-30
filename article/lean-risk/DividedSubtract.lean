import DividedSource
namespace Periodic.DividedSubtract
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedWeights Periodic.DividedSource

def pivot (a : Index) (k : ℕ) (x v : ℝ) := x^a.1 * (-x^2)^k * v^(a.2-k)

theorem piece (a : Index) (x v : ℝ) (k : ℕ) (hk : k < a.2) :
    ((x^2+v)/2)*(2*(-1:ℝ)^k * power (site a k) x v) =
    pivot a k x v - pivot a (k+1) x v := by
  simp only [power,site,pivot]
  rw [show a.2-1-k = a.2-(k+1) by omega,
      show a.2-k=a.2-(k+1)+1 by omega,pow_succ v,pow_succ (-x^2),
      pow_add,pow_mul,show -x^2=(-1:ℝ)*x^2 by ring,mul_pow]
  ring

theorem shell_sum {a : Index} {t : ℕ} (ha : a ∈ box (t+2)) (x v : ℝ) :
    ((x^2+v)/2) * (∑ b ∈ box t, shell a b * power b x v) =
    power a x v - power a x (-x^2) := by
  simp only [shell,sum_mul]
  rw [sum_comm,mul_sum]
  calc
    _ = ∑ k ∈ range a.2, (pivot a k x v - pivot a (k+1) x v) := by
      apply sum_congr rfl
      intro k hk
      have e := degree a k (mem_range.mp hk)
      have hi := inside.mp ha
      have h : site a k ∈ box t := inside.mpr (by omega)
      rw [← piece a x v k (mem_range.mp hk)]
      simp [ite_mul,h]
    _ = _ := by
      rw [sum_range_sub']
      simp [pivot,power]

#print axioms piece
#print axioms shell_sum
end
end Periodic.DividedSubtract
