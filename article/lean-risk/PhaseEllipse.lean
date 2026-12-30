import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace Periodic.PhaseEllipse
open Real
noncomputable section
set_option exponentiation.threshold 512
set_option maxHeartbeats 1500000

/-- Uniform scalar comparison for the two initial complex iterates. -/
theorem initial {x y : ℝ} (hx : 1.7875 ≤ x) (hu : x ≤ 3.3125) (hy : |y| ≤ 0.1375) :
    2.08 < (1+x^2-y^2)/2 ∧ |x*y| < 0.46 ∧
    2.55 < (1+((1+x^2-y^2)/2)^2-(x*y)^2)/2 := by
  have h : 2.08 < (1+x^2-y^2)/2 := by
    nlinarith [sq_abs y, pow_le_pow_left₀ (abs_nonneg y) hy 2]
  have g : |x*y| < 0.46 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < x)]
    nlinarith [abs_nonneg y]
  refine ⟨h,g,?_⟩
  nlinarith only [pow_le_pow_left₀ (by norm_num) h.le 2,
    pow_le_pow_left₀ (abs_nonneg _) g.le 2, sq_abs (x*y)]

/-- Bounds after taking absolute values in the descending square-root formula. -/
theorem invariant {y u : ℝ} (hy : 1.7875 ≤ y) (hv : u ≤ 2*0.14+0.16) :
    1 / √(y^2-u) < 0.61 ∧ u / (y + √(y^2-u)) < 0.14 := by
  have a : 1.65 ≤ √(y^2-u) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  constructor
  · rw [div_lt_iff₀ (by linarith : 0 < √(y^2-u))]
    linarith
  · rw [div_lt_iff₀ (by linarith : 0 < y + √(y^2-u))]
    linarith

def tail (k p : ℕ) : ℝ := 10^8 * (5/8)^(k+1) / ((1/10)^p * (1-5/8))
def cosine (n p : ℕ) : ℝ :=
  4*10^8 / ((6/5)^(n-1) * (6/5-1) * (4/25)^p * (1-5/8))

theorem cubic : tail 90 3 < 8/10^8 ∧ cosine 256 3 < 9/10^9 := by
  norm_num [tail, cosine]

theorem fourth : tail 96 4 < 43/10^9 ∧ cosine 272 4 < 3/10^9 := by
  norm_num [tail, cosine]

#print axioms initial
#print axioms invariant
#print axioms cubic
#print axioms fourth
end
end Periodic.PhaseEllipse
