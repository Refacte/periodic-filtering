import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Filter129.Coefficient
open Finset

theorem slot (a b : ℕ → ℝ) (k : ℕ) (H : ℝ)
    (ha : ∀ i ≤ k, |a i| ≤ H) :
    |∑ i ∈ range (k+1), a (k-i)*b i| ≤ H*∑ i ∈ range (k+1), |b i| := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (ha _ (Nat.sub_le _ _)) (abs_nonneg _)

theorem twoColumns (a b c d : ℕ → ℝ) (k : ℕ) (H η : ℝ) (h : 0 ≤ H)
    (ha : ∀ i ≤ k, |a i| ≤ H) (hc : ∀ i ≤ k, |c i| ≤ H)
    (hb : ∑ i ∈ range (k+1), |b i| ≤ η)
    (hd : ∑ i ∈ range (k+1), |d i| ≤ η) :
    |(∑ i ∈ range (k+1), a (k-i)*b i) +
     (∑ i ∈ range (k+1), c (k-i)*d i)| ≤ 2*H*η := by
  apply (abs_add_le _ _).trans
  linarith only [slot a b k H ha, slot c d k H hc,
    mul_le_mul_of_nonneg_left hb h, mul_le_mul_of_nonneg_left hd h]

theorem oneSlotCorrection (x y η : ℝ) (h : |x| ≤ 88008/0.81*η)
    (g : |y| ≤ 88008/0.81*η) : |x+y| ≤ 2*88008/0.81*η :=
  (abs_add_le _ _).trans (by linarith)

theorem allowance (k : ℕ) (hk : k ≤ 272) :
    2*((k:ℝ)+1)*15000000000/0.81 < 1.02*10^13 := by
  have hv : (k:ℝ) ≤ 272 := by exact_mod_cast hk
  norm_num
  linarith

theorem boundary : 2*((269:ℝ)+1)*15000000000/0.81 = 10^13 := by norm_num

theorem split_alias (x y s a b : ℝ) (h : |x-s| ≤ a) (g : |y| ≤ b) :
    |(x+y)-s| ≤ a+b := by
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add h g)

#print axioms slot
#print axioms twoColumns
#print axioms oneSlotCorrection
#print axioms allowance
#print axioms boundary
#print axioms split_alias
end Filter129.Coefficient
