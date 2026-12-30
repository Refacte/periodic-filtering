import CriticalMagnitudes
import CriticalFive
namespace Periodic.CriticalVariation
open Finset CriticalMagnitudes CriticalTriangle CriticalPolynomial CriticalLog
noncomputable section
set_option maxHeartbeats 1100000
variable {x y : ℝ} {M m i : ℕ}

theorem nonzero (hx : Band M x) : x ≠ 0 := by
  intro h
  have := hx.1
  rw [h, abs_zero, mul_zero] at this
  norm_num at this

theorem log_side (hx : Band M x) (hy : Band M y) :
    Real.log |x| - Real.log |y| ≤ 2*(M:ℝ)*|x-y| := by
  have ha := abs_pos.mpr (nonzero hx)
  have hb := abs_pos.mpr (nonzero hy)
  rw [← Real.log_div ha.ne' hb.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hb]
  linarith only [abs_sub_abs_le_abs_sub x y,
    mul_le_mul_of_nonneg_right hy.1 (abs_nonneg (x-y))]

theorem log_bound (hx : Band M x) (hy : Band M y) :
    |Real.log |x| - Real.log (|y|)| ≤ 2*(M:ℝ)*|x-y| := by
  have h := log_side hy hx
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, log_side hx hy⟩

theorem poles (hx : Band M x) (hy : Band M y) :
    |2/x-2/y| ≤ 8*(M:ℝ)^2*|x-y| := by
  have h0 := nonzero hx
  have h1 := nonzero hy
  rw [show 2/x-2/y = 2*(y-x)/(x*y) by field_simp, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2), abs_sub_comm y x, abs_mul,
    div_le_iff₀ (by positivity)]
  have h := mul_le_mul hx.1 hy.1 zero_le_one (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg (x-y))]

theorem power (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) (i : ℕ) :
    |x^i-y^i| ≤ 2*|x-y| := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hpow : |y^i| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (by linarith)
    rw [show x^(i+1)-y^(i+1) = (x^i-y^i)*x + y^i*(x-y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul ih hx (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right hpow (abs_nonneg (x-y))]

theorem polynomial_term (hm : 1 ≤ m) (hi : i ≤ m)
    (hx : m*|x| ≤ 1/2) (hy : m*|y| ≤ 1/2) :
    |coeff i*x^i - coeff i*y^i| ≤ |x-y| := by
  have h0 : (0:ℝ) < m := by positivity
  have hx' : |(m:ℝ)*x| ≤ 1/2 := by rw [abs_mul, abs_of_pos h0]; exact hx
  have hy' : |(m:ℝ)*y| ≤ 1/2 := by rw [abs_mul, abs_of_pos h0]; exact hy
  have hp := power hx' hy' i
  rw [mul_pow, mul_pow, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < (m:ℝ)^i), abs_of_pos h0] at hp
  rw [← mul_sub, abs_mul]
  apply (mul_le_mul_of_nonneg_right
    (CriticalRadius.coefficient (rows m) hm hi) (abs_nonneg _)).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hp]

theorem polynomial (hm : 1 ≤ m) (hx : m*|x| ≤ 1/2) (hy : m*|y| ≤ 1/2) :
    |poly coeff m x - poly coeff m y| ≤ ((m:ℝ)+1)*|x-y| := by
  unfold poly
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i hi => polynomial_term hm (Nat.le_of_lt_succ (mem_range.mp hi)) hx hy).trans
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]

def corrected (m : ℕ) (x : ℝ) : ℝ := D x + poly coeff m x

/-- A direct two-point estimate, with no derivative or sign assumption. -/
theorem corrected_bound (hm : 1 ≤ m) (hM : M = 32*m) (hx : Band M x) (hy : Band M y) :
    |corrected m x - corrected m y| ≤ 9*(M:ℝ)^2*|x-y| := by
  have he : (M:ℝ) = 32*m := by exact_mod_cast hM
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : m*|x| ≤ 1/2 := by
    have h := hx.2
    rw [he] at h
    linarith
  have h2 : m*|y| ≤ 1/2 := by
    have h := hy.2
    rw [he] at h
    linarith
  have h3 : 2*(M:ℝ)+(m+1:ℝ) ≤ (M:ℝ)^2 := by rw [he]; nlinarith
  unfold corrected D
  rw [add_sub_add_comm, sub_sub_sub_comm]
  apply (abs_add_le _ _).trans
  have ha := (abs_sub (2/x-2/y) (Real.log |x| - Real.log |y|)).trans
    (add_le_add (poles hx hy) (log_bound hx hy))
  linarith only [ha, polynomial hm h1 h2, mul_le_mul_of_nonneg_right h3 (abs_nonneg (x-y))]

#print axioms nonzero
#print axioms log_side
#print axioms log_bound
#print axioms poles
#print axioms power
#print axioms polynomial_term
#print axioms polynomial
#print axioms corrected_bound
end
end Periodic.CriticalVariation

