import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open Finset
namespace Filter126.Gram
variable {ι κ : Type*}

theorem square (I : Finset ι) (v c : ι → ℝ) (x : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, c i*c j*(x*v i*v j)) =
      x * (∑ i ∈ I, c i * v i)^2 := by
  rw [sq, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem gram (I : Finset ι) (J : Finset κ) (v : κ → ι → ℝ)
    (w : κ → ℝ) (c : ι → ℝ)
    (hw : ∀ j ∈ J, 0 < w j)
    (hc : ∃ j ∈ J, ∑ i ∈ I, c i * v j i ≠ 0) :
    0 < ∑ i ∈ I, ∑ k ∈ I, c i*c k*(∑ j ∈ J, w j*v j i*v j k) := by
  simp_rw [mul_sum]
  have h : (∑ i ∈ I, ∑ k ∈ I, ∑ j ∈ J, c i * c k * (w j*v j i*v j k)) =
      ∑ j ∈ J, w j * (∑ i ∈ I, c i * v j i)^2 := by
    simp_rw [← square I _ c]
    conv_lhs =>
      arg 2; ext i
      rw [sum_comm]
    rw [sum_comm]
  rw [h]
  obtain ⟨j,hj,hv⟩ := hc
  exact sum_pos' (fun k hk => mul_nonneg (hw k hk).le (sq_nonneg _))
    ⟨j,hj,mul_pos (hw j hj) (sq_pos_of_ne_zero hv)⟩

theorem obstruction (a b l : ℝ) (h : l*a < b) : l*a-b < 0 :=
  sub_neg.mpr h

#print axioms square
#print axioms gram
#print axioms obstruction
end Filter126.Gram
