import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Filter117.Bridge

theorem frame (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hs : x ≤ 1/2450) (hc : a ≤ 0.0094*x) :
    (1+5.21*x+2.5*(980*a+0.04*x))/(1-2.5*(980*a+0.04*x)) ≤
    1+6*x+5100*a := by
  have e : 0.99 ≤ 1-2.5*(980*a+0.04*x) := by linarith
  apply (div_le_iff₀ (by linarith : 0 < 1-2.5*(980*a+0.04*x))).2
  linarith [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 6*x+5100*a)]

theorem shifted (x : ℝ) (hx : 0 ≤ x) (hs : x ≤ 1/2450)
    (K p : ℕ) (h : K+72 ≤ p) :
    (1+54*x)*(1+x)^K ≤ (1-10*x)*(1+x)^p := by
  have h1 : 1+72*x ≤ (1+x)^72 := by
    have t := one_add_mul_le_pow (show (-2:ℝ) ≤ x by linarith) 72
    norm_num at t
    linarith
  have h2 : 1+54*x ≤ (1-10*x)*(1+72*x) := by nlinarith
  have h3 : 0 ≤ 1-10*x := by linarith
  calc
    _ ≤ (1-10*x)*(1+72*x)*(1+x)^K := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (1-10*x)*((1+x)^K*(1+72*x)) := by ring
    _ ≤ (1-10*x)*((1+x)^K*(1+x)^72) := by gcongr
    _ ≤ (1-10*x)*(1+x)^p := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) h) h3

theorem fixed (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) (hs : x ≤ 1/2450) :
    1+6*x+5100*r ≤ (1-x)*(1+x)^9*Real.exp (6500*r) := by
  have h1 : 1+9*x ≤ (1+x)^9 := by
    have t := one_add_mul_le_pow (show (-2:ℝ) ≤ x by linarith) 9
    norm_num at t
    linarith
  have h2 : 1+6*x ≤ (1-x)*(1+9*x) := by nlinarith
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-x by linarith))
  calc
    _ ≤ (1+6*x)*(6500*r+1) := by nlinarith
    _ ≤ _ := mul_le_mul h3 (Real.add_one_le_exp _) (by positivity)
      (by linarith)

theorem finite (r w : ℕ → ℝ) (j n : ℕ) (h : j ≤ n)
    (base : r n ≤ w n) (step : ∀ i, j ≤ i → i < n → r (i+1) ≤ w (i+1) → r i ≤ w i) :
    r j ≤ w j := by
  induction n,h using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    exact ih (step n hn (by omega) base) (fun i hi hlt => step i hi (by omega))

#print axioms frame
#print axioms shifted
#print axioms fixed
#print axioms finite
end Filter117.Bridge
