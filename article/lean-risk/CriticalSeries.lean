import CriticalDegree
import CriticalLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace Periodic.CriticalSeries
open CriticalDegree CriticalLog Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {x : ℝ}

theorem split (x : ℝ) (n : ℕ) :
    source n * x^(n+1) = (-x/2)^(n+1) - (-x/2)^(n+1) / (n+1:ℝ) := by
  unfold source
  rw [div_pow, show -x = (-1:ℝ)*x by ring, mul_pow]
  field_simp
  ring

theorem geometric (h : |x| ≤ 1/2) (n : ℕ) :
    |(1-x)⁻¹ - 1 - ∑ i ∈ range n, x^(i+1)| ≤ 2*|x|^(n+1) := by
  have he : (1-x)⁻¹ - 1 - ∑ i ∈ range n, x^(i+1) = x^(n+1)/(1-x) := by
    have hd : 0 < 1-x := by linarith [(abs_le.mp h).2]
    have hs := geom_sum_mul x (n+1)
    rw [sum_range_succ', pow_zero] at hs
    field_simp
    linarith only [hs]
  have h1 : 1/2 ≤ 1-x := by linarith [(abs_le.mp h).2]
  rw [he, abs_div, abs_pow, abs_of_pos (by linarith : 0 < 1-x)]
  apply (div_le_iff₀ (by linarith : 0 < 1-x)).mpr
  linarith only [mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg x) (n+1))]

theorem logarithm (h : |x| ≤ 1/2) (n : ℕ) :
    |Real.log (1-x) + ∑ i ∈ range n, x^(i+1)/(i+1:ℝ)| ≤ 2*|x|^(n+1) := by
  rw [add_comm]
  apply (Real.abs_log_sub_add_sum_range_le (by linarith : |x| < 1) n).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-|x|)]
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg x) (n+1))]

theorem taylor (h : |x| ≤ 1) (m : ℕ) :
    |E x - ∑ n ∈ range (m+1), source n * x^(n+1)| ≤ |x|^(m+2) := by
  have ha : |-x/2| = |x|/2 := by rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh : |-x/2| ≤ 1/2 := by rw [ha]; linarith
  have he : E x = (1-(-x/2))⁻¹ + Real.log (1-(-x/2)) - 1 := by
    unfold E
    rw [show 1-(-x/2) = 1+x/2 by ring, show 2+x = 2*(1+x/2) by ring]
    field_simp
  rw [he]
  simp_rw [split, sum_sub_distrib]
  have h1 := geometric hh (m+1)
  have h2 := logarithm hh (m+1)
  have h3 : 4*|-x/2|^(m+2) ≤ |x|^(m+2) := by
    rw [ha, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hm : (4:ℝ) ≤ 2^(m+2) :=
      le_trans (by norm_num : (4:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith only [mul_le_mul_of_nonneg_right hm (pow_nonneg (abs_nonneg x) (m+2))]
  apply abs_le.mpr
  obtain ⟨hl,hu⟩ := abs_le.mp h1
  obtain ⟨hl',hu'⟩ := abs_le.mp h2
  constructor <;> linarith only [hl,hu,hl',hu',h3]

#print axioms split
#print axioms geometric
#print axioms logarithm
#print axioms taylor
end
end Periodic.CriticalSeries

