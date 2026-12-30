import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Periodic.RatioCut
variable {H b E F R x y : ℝ}

/-- Scalar implications of the two moment propagations. -/
theorem drop (he : 0 < E) (hb : 0 < b) (hu : b < 0.30)
    (hh : H * 1.95^2 < b^4) (hl : 7/4 < H * E) (hr : F*b < 2.3) :
    821 < E ∧ 107 * F < E := by
  have h3 : b^3 < 0.027 := by
    nlinarith [mul_lt_mul_of_pos_right hu (show 0 < b^2 by positivity),
      mul_lt_mul_of_pos_right hu hb]
  have h4 : b^4 < 0.0081 := by
    nlinarith [mul_lt_mul_of_pos_right h3 hb]
  have t : 6.654375 < E*b^4 := by
    nlinarith [mul_lt_mul_of_pos_right hh he]
  have u : F*b^4 < 0.0621 := by
    nlinarith [mul_lt_mul_of_pos_right hr (show 0 < b^3 by positivity)]
  constructor
  · nlinarith [mul_lt_mul_of_pos_right h4 he]
  · by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ b^4 by positivity)]

theorem small (hf : 0 < F) (hb : 0 < b) (hu : b < 0.30)
    (hh : H * 1.95^2 < b^4) (hr : F*b < 2.3) :
    H * (2*F) < 0.033 := by
  have h3 : b^3 < 0.027 := by
    nlinarith [mul_lt_mul_of_pos_right hu (show 0 < b^2 by positivity),
      mul_lt_mul_of_pos_right hu hb]
  have u : F*b^4 < 0.0621 := by
    nlinarith [mul_lt_mul_of_pos_right hr (show 0 < b^3 by positivity)]
  nlinarith [mul_lt_mul_of_pos_right hh hf]

theorem contract (h : 0 ≤ H) (hu : H ≤ 0.0025) (hr : H*R ≤ 0.033)
    (hn : 0 ≤ R) : 1.02 * H^3 * R^2 ≤ 0.000003 := by
  have t : (H*R)^2 ≤ 0.033^2 := by nlinarith [mul_nonneg h hn]
  nlinarith [mul_le_mul_of_nonneg_left t h]

theorem step {C : ℝ} {n : ℕ} (h : 0 ≤ H)
    (hx : x ≤ 0.51*H + 0.000003*y)
    (hy : y ≤ 0.52*H+C*0.000003^n) :
    x ≤ 0.52*H+C*0.000003^(n+1) := by
  rw [pow_succ]
  linarith

theorem cutoff {C : ℝ} {n : ℕ} (hf : 0 < F) (hs : H*(2*F) < 0.033)
    (hx : x ≤ 0.52*H+C*0.000003^n)
    (ht : 2*F*C*0.000003^n ≤ 0.89) : x*(2*F) < 0.91 := by
  nlinarith [mul_le_mul_of_nonneg_right hx hf.le]

#print axioms drop
#print axioms small
#print axioms contract
#print axioms step
#print axioms cutoff
end Periodic.RatioCut
