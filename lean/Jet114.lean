import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Filter114.Jet
-- Fixed linear inverse times a residual. This estimate does not require the
-- proposed center to match the true jet to the final order of accuracy.
theorem corrected (x approx he Q : ℝ)
    (affine : |x - approx| ≤ 10*Q)
    (gauge : |he| ≤ 1.001) (budget : Q ≤ 4*10^(-165:ℤ)) :
    |he*(x-approx)/2| ≤ 3*10^(-164:ℤ) := by
  rw [abs_div, abs_mul]
  have h := mul_le_mul gauge affine (abs_nonneg _) (by norm_num)
  norm_num at h ⊢
  norm_num at budget
  linarith

-- Relative size of the first negative-endpoint correction.
theorem slope (A s : ℝ) (ha : 19.73 < A) (hs : s < -29.24)
    (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 233) :
    2.48 < (-A*s)/((k:ℝ)-1) := by
  have hp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ht : (k:ℝ) ≤ 233 := by exact_mod_cast hu
  apply (lt_div_iff₀ (by linarith : 0 < (k:ℝ)-1)).mpr
  nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hs)]

theorem twoTerms (F G R x : ℝ) (fg : 7*G ≤ 10*F) (gp : 0 < G)
    (r : 2.48 ≤ R) (fit : |x-(F-G)| ≤ (3/20)*(F+G)) :
    |x-((1+R)*F-G)| > F := by
  have hu := (abs_le.mp fit).2
  have hp : 0 < F := by linarith
  have hh := mul_le_mul_of_nonneg_right r hp.le
  have hl := neg_le_abs (x-((1+R)*F-G))
  linarith

#print axioms corrected
#print axioms slope
#print axioms twoTerms
end Filter114.Jet
