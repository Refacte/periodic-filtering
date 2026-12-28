import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace Filter108.Cone108
set_option maxHeartbeats 2000000

theorem spread (a q s y x : ℝ) (hx : x ≤ y)
    (hq : a+s ≤ q) :
    a*(y-x)+s*(y-x) ≤ q*y-q*x := by
  have := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hx)
  linarith

theorem envelopeStep (l r d m : ℝ) (hl : l+d ≤ m) (hr : r+d ≤ m) :
    max l r + d ≤ m := by
  rcases le_total l r with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem envelopeBound (x a b q d c : ℝ)
    (hq : x ≤ q) (hab : a ≤ b) (h : (b-a)*q ≤ d) :
    b*x-c ≤ a*x-c+d := by
  nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hab)]

theorem slotLoss (i j f g d e : ℝ) (hi : 0 ≤ i)
    (h : g + 2*d ≤ f) (he : e ≤ d) :
    j*f+i*(g+e) ≤ (j+i)*f-i*d := by
  nlinarith [mul_le_mul_of_nonneg_left (show g+e ≤ f-d by linarith) hi]

theorem bandLoss (n j x p q : ℝ) (hx : x ≤ p*n) (hy : q*j ≤ x) :
    j*(q-p) ≤ p*(n-j) := by
  linarith

theorem payOutside (n j x p q d e : ℝ) (hp : 0 < p) (hq : p < q)
    (hj : 0 ≤ j) (hx : x ≤ p*n) (hy : q*j ≤ x)
    (he : 0 ≤ e) (hd : e*p ≤ d*(q-p)) :
    e*j ≤ d*(n-j) := by
  have h := mul_le_mul_of_nonneg_left (bandLoss n j x p q hx hy) he
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hq)
  have hnj : j ≤ n := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith [mul_le_mul_of_nonneg_right hq.le hj]
  nlinarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hnj)]

theorem attain (b x q m : ℝ) (hb : 0 < b)
    (h : b*x = m) (hx : x = q) : x = m/b := by
  rw [eq_div_iff hb.ne']
  rw [← h, hx]
  ring

theorem spreadGap (a b q t : ℝ) (hq : 0 < q) (hab : a < b) (ht : t < b*q) :
    max (a*q) t < b*q := by
  exact max_lt (mul_lt_mul_of_pos_right hab hq) ht

theorem coneAbsorb (c m u : ℝ) (h : m ≤ c+u*m)
    (hm : 0 ≤ m) (hu : u ≤ 1/2) : m ≤ 2*c := by
  nlinarith [mul_le_mul_of_nonneg_right hu hm]
#print axioms spread
#print axioms envelopeStep
#print axioms envelopeBound
#print axioms slotLoss
#print axioms bandLoss
#print axioms payOutside
#print axioms attain
#print axioms spreadGap
#print axioms coneAbsorb

end Filter108.Cone108
end
