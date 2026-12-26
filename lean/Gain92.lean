import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter92.Gain92
set_option maxHeartbeats 1200000

/- One row of the half-line inverse for geometric forcing. The boundary
   series is truncated only later in the analytic argument. -/
theorem geometricRow {a b r ρ σ D : ℝ} (n : ℕ) (hD : D ≠ 0)
    (hd : a*ρ^2+b*ρ+r*a = ρ*D) (hs : a*σ^2+b*σ+r*a=0) :
    a*((ρ^(n+2)-σ^(n+2))/D) + b*((ρ^(n+1)-σ^(n+1))/D)
       + r*a*((ρ^n-σ^n)/D) = ρ^(n+1) := by
  simp only [pow_add, pow_one]
  field_simp
  linear_combination ρ^n*hd - σ^n*hs

theorem forcedNonzero {c d r s : ℝ} (hc : c ≠ 0) (hr : r ≠ 0) (h : r ≠ s) :
    c*r+d*s ≠ 0 ∨ c*r^2+d*s^2 ≠ 0 := by
  by_contra hv
  push Not at hv
  have hne := mul_ne_zero (mul_ne_zero hc hr) (sub_ne_zero.mpr h)
  apply hne
  linear_combination hv.2 - s*hv.1

theorem scaledSquareSum {n : ℕ} (w v : ℕ → ℝ) (M d C : ℝ)
    (hw : ∀ i ∈ Finset.range n, 0 ≤ w i)
    (hv : ∀ i ∈ Finset.range n, 0 ≤ v i ∧ v i ≤ M)
    (hM : 0 ≤ M) (h : ∑ i ∈ Finset.range n, w i*v i ≤ C*d) :
    ∑ i ∈ Finset.range n, w i*(v i)^2 ≤ M*C*d := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, M*(w i*v i) := by
      apply Finset.sum_le_sum
      intro i hi
      have p := mul_le_mul_of_nonneg_left (hv i hi).2
        (mul_nonneg (hw i hi) (hv i hi).1)
      linarith
    _ = M*(∑ i ∈ Finset.range n, w i*v i) := by rw [Finset.mul_sum]
    _ ≤ _ := by rw [mul_assoc M]; exact mul_le_mul_of_nonneg_left h hM

theorem geometricProduct {x r : ℝ} (hr : r ≠ 0) (hx : r - x ≠ 0) :
    (x/r)/(1-x/r) = x/(r-x) := by
  have h : 1-x/r ≠ 0 := by
    rw [← div_self hr, ← sub_div]
    exact div_ne_zero hx hr
  field_simp

theorem gainRemainder {F0 Fc Fm A d C D : ℝ} (h : |(F0-Fc)-d^4*A| ≤ C*d^5)
    (hmin : Fm ≤ Fc) (hcurv : Fc-Fm ≤ D*d^5) :
    |(F0-Fm)-d^4*A| ≤ (C+D)*d^5 := by
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

#print axioms geometricRow
#print axioms forcedNonzero
#print axioms scaledSquareSum
#print axioms geometricProduct
#print axioms gainRemainder

end Filter92.Gain92
end
