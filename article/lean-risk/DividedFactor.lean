import DividedBound
namespace Periodic.DividedFactor
noncomputable section
open Finset
set_option maxHeartbeats 1800000

theorem ratio {i m : ℕ} {r : ℝ} (hi : i ≤ m) (hr : 0 ≤ r) (hm : m*r ≤ (1:ℝ))
    (k : ℕ) : (i.choose k : ℝ) / (k+1:ℝ) * r^k ≤ 1/((k+1).factorial : ℝ) := by
  have h := Nat.descFactorial_le_pow i k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have hc : (k.factorial : ℝ) * i.choose k ≤ (i:ℝ)^k := by exact_mod_cast h
  have h1 : (i:ℝ) * r ≤ 1 := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hr).trans hm
  have h2 := pow_le_one₀ (by positivity : 0 ≤ (i:ℝ)*r) h1 (n:=k)
  rw [mul_pow] at h2
  have h3 := (mul_le_mul_of_nonneg_right hc (pow_nonneg hr k)).trans h2
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (0:ℝ) < k.factorial := by positivity
  field_simp
  nlinarith only [h3]

theorem column_sum {i m : ℕ} {r : ℝ} (hi : i ≤ m) (hr : 0 ≤ r) (hm : m*r ≤ (1:ℝ)) :
    ∑ k ∈ range i, ((i.choose (k+1) : ℝ) / ((k+1:ℕ)+1:ℝ) * r^(k+1)) ≤ 3/4 := by
  refine (sum_le_sum (fun k _ => ratio hi hr hm (k+1))).trans ?_
  have h := DividedBound.series i
  have hn : (0:ℝ) ≤ 3/2 / (i+2).factorial := by positivity
  exact h.trans (sub_le_self _ hn)

#print axioms ratio
#print axioms column_sum
end
end Periodic.DividedFactor
