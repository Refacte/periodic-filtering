import EscapeDecision
import Mathlib.Analysis.SpecialFunctions.Exponential
namespace Periodic.EscapeSeries
noncomputable section
open Real Filter Finset
open scoped Topology
set_option maxHeartbeats 1000000
variable {a x : ℝ} {D K n : ℕ}

def partialSum (x : ℝ) (n : ℕ) := ∑ i ∈ range n, x^i / (i.factorial:ℝ)

theorem partial_limit (x : ℝ) : Tendsto (partialSum x) atTop (𝓝 (exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat

theorem partial_le (hx : 0 ≤ x) (n : ℕ) : partialSum x n ≤ exp x :=
  Real.sum_le_exp_of_nonneg hx n

/-- Compare the omitted part with the full series at four times the argument. -/
theorem finite_tail (hx : 0 ≤ x) (hn : K+1 ≤ n) :
    (partialSum x n - partialSum x (K+1)) * 4^(K+1) ≤ exp (4*x) := by
  unfold partialSum
  rw [← Finset.sum_range_add_sum_Ico _ hn, add_sub_cancel_left, Finset.sum_mul]
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 4*x) n)
  calc
    _ ≤ ∑ i ∈ Finset.Ico (K+1) n, (4*x)^i/(i.factorial:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Finset.mem_Ico.mp hi).1
      rw [mul_pow, mul_div_assoc, mul_comm (4^i)]
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      · intro i _ _
        positivity

theorem weighted_tail (hx : 0 ≤ x) (K : ℕ) :
    (exp x - partialSum x (K+1)) * 4^(K+1) ≤ exp (4*x) := by
  apply le_of_tendsto (((partial_limit x).sub_const (partialSum x (K+1))).mul_const _)
  filter_upwards [eventually_ge_atTop (K+1)] with n hn
  exact finite_tail hx hn

theorem major (h : 8*x ≤ K) : exp (4*x) ≤ (2:ℝ)^K := by
  have hp : exp (1/2) ≤ 2 := by
    have a := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    norm_num at a
    exact a
  exact (exp_le_exp.mpr (by linarith : 4*x ≤ (K:ℝ)*(1/2))).trans
    (by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le hp _)

/-- A quarter of one dyadic grid unit covers the entire tail. -/
theorem truncation (hx : 0 ≤ x) (h : 8*x ≤ K) (hd : D ≤ K) :
    exp x - partialSum x (K+1) ≤ (1/(2:ℝ)^D)/4 := by
  have he := (weighted_tail hx K).trans (major h)
  rw [pow_succ, show (4:ℝ)^K = 2^K*2^K by rw [← mul_pow]; norm_num] at he
  have hu : exp x - partialSum x (K+1) ≤ (1/(2:ℝ)^K)/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4), le_div_iff₀ (by positivity : (0:ℝ) < 2^K)]
    apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 2^K)).mp
    linarith
  exact hu.trans (div_le_div_of_nonneg_right (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd)) (by norm_num))

#print axioms partial_limit
#print axioms partial_le
#print axioms finite_tail
#print axioms weighted_tail
#print axioms major
#print axioms truncation
end
end Periodic.EscapeSeries
