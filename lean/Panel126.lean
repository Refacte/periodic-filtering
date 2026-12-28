import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace Filter126.Panel
variable {ι : Type*}

theorem prices (I : Finset ι) (v w H : ι → ℝ) (F : ℝ)
    (hv : ∀ i ∈ I, 0 ≤ v i)
    (hw : ∀ i ∈ I, -H i ≤ w i)
    (hF : F = ∑ i ∈ I, v i * w i) :
    -(∑ i ∈ I, v i * H i) ≤ F := by
  rw [hF, ← sum_neg_distrib]
  apply sum_le_sum
  intro i hi
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (hw i hi) (hv i hi)

theorem positive (I : Finset ι) (v w H : ι → ℝ) (F C E h : ℝ)
    (hv : ∀ i ∈ I, 0 ≤ v i) (hw : ∀ i ∈ I, -H i ≤ w i)
    (hF : F = ∑ i ∈ I, v i * w i) (he : -E ≤ h)
    (gap : ∑ i ∈ I, v i * H i < C-E) :
    0 < C+h+F := by linarith [prices I v w H F hv hw hF]

theorem safe_step (R U F L E : ℝ) (hF : L ≤ F)
    (h : |U| ≤ E) (hb : -R ≤ L-E) :
    -R ≤ F+U := by
  linarith [(abs_le.mp h).1]

theorem residual (m x e r a : ℝ) (he : -e ≤ x)
    (ha : 0 ≤ a) (hr : -r ≤ m)
    (h : a*e + r < 1) : 0 < 1 + a*x + m := by
  linarith [mul_le_mul_of_nonneg_left he ha]

#print axioms prices
#print axioms positive
#print axioms safe_step
#print axioms residual
end Filter126.Panel
