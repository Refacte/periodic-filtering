import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Dimension-free tap estimate from local ramp inequalities. The local slope
bound uses μ, the mass in a long gap, and M, the larger absolute value of
the trial kernel at the two true switches. The error Z covers the primitive
replacement. Finite sets suffice before taking a monotone limit. -/
namespace Filter73
open Real Finset
set_option maxHeartbeats 700000

theorem solve_ramp {M μ r : ℝ} (hu : 0 ≤ μ) (hr : 0 ≤ r)
    (h : M^2 ≤ (μ + 200/79*M)*r) :
    M ≤ √(μ*r) + 200/79*r := by
  by_contra! hk
  have hy := Real.sqrt_nonneg (μ*r)
  have hz : 0 < M := by linarith
  have hb : 0 < M - 200/79*r - √(μ*r) := by linarith
  have hw : √(μ*r) < M := by linarith
  nlinarith only [h, Real.sq_sqrt (mul_nonneg hu hr), mul_pos hz hb,
    mul_le_mul_of_nonneg_left hw.le hy]

theorem massSum {ι : Type*} (s : Finset ι) (μ r M : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ μ i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hm : ∀ i ∈ s, (M i)^2 ≤ (μ i + 200/79*M i)*r i)
    {R : ℝ} (ht : ∑ i ∈ s, μ i ≤ 1) (hs : ∑ i ∈ s, r i ≤ R) :
    ∑ i ∈ s, M i ≤ √R + 200/79*R := by
  have hb : (∑ i ∈ s, √(μ i*r i))^2 ≤ (∑ i ∈ s, μ i) * ∑ i ∈ s, r i :=
    sum_sq_le_sum_mul_sum_of_sq_eq_mul s hu hr
      (fun i hi => Real.sq_sqrt (mul_nonneg (hu i hi) (hr i hi)))
  have hc : ∑ i ∈ s, √(μ i*r i) ≤ √R := by
    apply Real.le_sqrt_of_sq_le
    exact hb.trans ((mul_le_mul_of_nonneg_right ht (sum_nonneg hr)).trans
      (by simpa using hs))
  have hd := sum_le_sum (s := s) (fun i hi => solve_ramp (hu i hi) (hr i hi) (hm i hi))
  rw [sum_add_distrib, ← mul_sum] at hd
  linarith

theorem tapBound {ι : Type*} (s : Finset ι) (μ r M Z errors : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ μ i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hm : ∀ i ∈ s, (M i)^2 ≤ (μ i + 200/79*M i)*r i)
    (he : ∀ i ∈ s, errors i ≤ 400/79*(M i+Z i))
    {R E taps : ℝ} (ht : ∑ i ∈ s, μ i ≤ 1) (hs : ∑ i ∈ s, r i ≤ R)
    (hz : ∑ i ∈ s, Z i ≤ E) (hj : taps ≤ 3*∑ i ∈ s, errors i) :
    taps ≤ 1200/79*(√R + 200/79*R + E) := by
  have h := massSum s μ r M hu hr hm ht hs
  have hb := sum_le_sum he
  rw [← mul_sum, sum_add_distrib] at hb
  linarith

theorem seriesBound {R E taps ε : ℝ} (hh : R ≤ ε) (hr : 0 ≤ R) (hE : 2*E ≤ R)
    (he : ε ≤ 1/80) (ht : taps ≤ 1200/79*(√R + 200/79*R + E)) :
    taps ≤ 21 * √ε := by
  have hs : √ε ≤ 9/80 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (hr.trans hh)]
    linarith
  have hc := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg ε)
  rw [← sq, Real.sq_sqrt (hr.trans hh)] at hc
  linarith [Real.sqrt_le_sqrt hh,Real.sqrt_nonneg ε]

#print axioms solve_ramp
#print axioms massSum
#print axioms tapBound
#print axioms seriesBound
end Filter73
