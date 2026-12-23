import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter80.Taper
set_option maxHeartbeats 950000

theorem halfCorrection (u : ℝ) :
    8*((u+1/2)/8-1/24) = u+1/6 := by ring

theorem nonpositive {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    (x-s)^2 ≤ x^2+s^2 := by nlinarith

theorem positive (x s : ℝ) :
    (x-s)^2 ≤ 11*x^2/10+11*s^2 := by nlinarith [sq_nonneg (x+10*s)]

theorem absorb {a r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    3*a^2*(r+3*q/4)+a*q ≤ (3*a^2+1/3)*(r+q) := by
  nlinarith [mul_nonneg hq (sq_nonneg (3*a-2))]

theorem cubic {a : ℝ} (ha : 0 ≤ a) :
    a^2*(3+27/2*(1-a))+1/3 ≤ 4 := by
  nlinarith [mul_nonneg (show 0 ≤ 27*a/2+11/2 by linarith) (sq_nonneg (a-22/27))]

theorem four {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hc : a = 1 ∨ 75*a^2*r=1) :
    18/100*(1-a)+(3*a^2+1/3)*r ≤ 4*r := by
  rcases hc with h|h
  · rw [h]
    linarith
  · have k := mul_le_mul_of_nonneg_right (cubic ha) hr
    have w := congrArg (fun t : ℝ => (1-a)*t) h
    dsimp at w
    nlinarith

theorem step {p q r u t d : ℝ} (he : d ≤ p-q+u/8)
    (hb : q-r ≤ 4*d+t) :
    q-r ≤ 4/5*(p-r)+(u/2+t)/5 := by linarith

theorem halve : (4/5:ℝ)^4 < 1/2 := by norm_num

#print axioms halfCorrection
#print axioms nonpositive
#print axioms positive
#print axioms absorb
#print axioms cubic
#print axioms four
#print axioms step
#print axioms halve
end Filter80.Taper
end
