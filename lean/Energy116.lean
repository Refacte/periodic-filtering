import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Filter116.Energy
theorem cutoff_cost (h : ℕ → ℝ) (L : ℕ)
    (hs : Summable fun j => ((L + (j:ℕ) : ℝ) * h j)^2) :
    (L:ℝ)^2 * (∑' j, (h j)^2) ≤ ∑' j, ((L + (j:ℕ) : ℝ) * h j)^2 := by
  have hm (j : ℕ) : (L:ℝ)^2 * (h j)^2 ≤ ((L + (j:ℕ) : ℝ) * h j)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right (by positivity)) _) (sq_nonneg _)
  have hs' := Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg (L:ℝ))
    (sq_nonneg (h j))) hm hs
  rw [← tsum_mul_left]
  exact hs'.tsum_le_tsum hm hs

theorem Poincare225 (h : ℕ → ℝ)
    (hs : Summable fun j => ((225 + (j:ℕ) : ℝ) * h j)^2)
    (hb : (∑' j, ((225 + (j:ℕ) : ℝ) * h j)^2) ≤ (2299.5:ℝ)^2) :
    (∑' j, (h j)^2) ≤ (10.22:ℝ)^2 := by
  have t := cutoff_cost h 225 (by simpa using hs)
  norm_num at t
  linarith

-- Retained, damped, measured, alias, damping, tail, full, N, r, B.
theorem grid (x d e a l t y n r b : ℝ)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hn : 0 < n) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (h1 : x ≤ d+l) (h2 : d ≤ e+a)
    (h3 : l ≤ (1-r)*b) (z : ℕ) (h4 : a^2 ≤ 2*(r^z*b/n)^2)
    (h5 : n*t ≤ b) (h6 : y^2 = x^2+t^2) :
    y^2 ≤ (e+(1-r)*b+3*r^z*b/(2*n))^2+(b/n)^2 := by
  have ha : a ≤ 3*r^z*b/(2*n) := by
    apply le_of_sq_le_sq _ (by positivity)
    have h : 3*r^z*b/(2*n) = (3/2)*(r^z*b/n) := by ring
    rw [h]
    nlinarith [sq_nonneg (r^z*b/n)]
  have hx' : x ≤ e+(1-r)*b+3*r^z*b/(2*n) := by linarith
  rw [h6]
  exact add_le_add (pow_le_pow_left₀ hx hx' 2)
    (pow_le_pow_left₀ ht ((le_div_iff₀ hn).mpr (by linarith)) 2)

theorem threshold (x c w b e : ℝ) (wc : 0 < w) (he : 0 < e)
    (hm : b < e*|c|) (hy : e*|w*x-c| ≤ b) :
    (0 < c → 0 < x) ∧ (c < 0 → x < 0) := by
  have hh := lt_of_mul_lt_mul_left (hy.trans_lt hm) he.le
  constructor
  · intro h
    rw [abs_of_pos h] at hh
    by_contra! z
    linarith [(abs_lt.mp hh).1, mul_nonpos_of_nonneg_of_nonpos wc.le z]
  · intro h
    rw [abs_of_neg h] at hh
    by_contra! z
    linarith [(abs_lt.mp hh).2, mul_nonneg wc.le z]

theorem cubic_tail (a B v : ℝ) (ha : 0 < a) (hv : 1 ≤ v)
    (cost : 227*226*B ≤ a^3) :
    B < a*(a+1)*(a+2)*v/(227*226) := by
  have h1 : a^3 < a*(a+1)*(a+2) := by nlinarith [sq_nonneg a]
  have h2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ a*(a+1)*(a+2) by positivity)
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<227*226)]
  linarith

theorem monotone_normalization (x y r n : ℝ)
    (hy : y < 1) (hy0 : 0 ≤ y)
    (loss : 1-r ≤ 1/n^2) (gain : 1/n^2 < y-x) : x < r*y := by
  have h := mul_le_mul_of_nonneg_right loss hy0
  have p := mul_le_of_le_one_right (show 0 ≤ 1/n^2 by positivity) hy.le
  nlinarith

#print axioms cutoff_cost
#print axioms Poincare225
#print axioms grid
#print axioms threshold
#print axioms cubic_tail
#print axioms monotone_normalization
end Filter116.Energy
