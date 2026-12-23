import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Filter79.Centered
set_option maxHeartbeats 600000

theorem split {a b h k q f : ℝ} (he : f+b=a-q-k) :
    f+(b+k/2)=(a+h/2)-(q+h/2+k/2) := by linarith

theorem taper {r : ℝ} (hl : 0 ≤ r) :
    5/3*(1-r)+2/9*|1-2*r| ≤ 2-r := by
  rcases le_total 0 (1-2*r) with h|h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

theorem switchCharge (h a c : ℝ) :
    h/4*((c-a/4)^2+(c+a/4)^2)+((c+a/4)^3-(c-a/4)^3)/3 =
    (h+a)*c^2/2+(3*h+a)*a^2/96 := by ring

theorem cap {a : ℝ} (ha : 0 ≤ a) :
    a^2*(4+31*(1-a))+1/4 ≤ 7 := by
  have k : 0 ≤ (31*a+35/3)*(a-70/93)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

theorem convexCharge {a p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    4*a^2*(p+3*q/4)+a*q ≤ (4*a^2+1/4)*(p+q) := by
  nlinarith [mul_nonneg (sq_nonneg (a-1/2)) hq]

theorem seven {a r : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (hr : 0 ≤ r)
    (hc : a = 1 ∨ 90*a^2*r=1) :
    343/1000*(1-a)+(4*a^2+1/4)*r ≤ 7*r := by
  rcases hc with h|h
  · rw [h]
    linarith
  · have k := mul_le_mul_of_nonneg_right (cap ha) hr
    have w := congrArg (fun t : ℝ => (1-a)*t) h
    dsimp at w
    nlinarith

theorem adjacent {p q r u t d : ℝ} (he : d ≤ p-q+u/8)
    (hb : q-r ≤ 7*d+t) :
    q-r ≤ 7/8*(p-r)+(7*u/8+t)/8 := by linarith

theorem interval {p q r u t d a b : ℝ} (he : d ≤ p-q+u/8)
    (hb : q-r ≤ 7*d+t) (hp : p ≤ b) (hq : a ≤ q) :
    a-7*(b-a+u/8)-t ≤ r := by linarith

#print axioms split
#print axioms taper
#print axioms switchCharge
#print axioms cap
#print axioms convexCharge
#print axioms seven
#print axioms adjacent
#print axioms interval
end Filter79.Centered
end
