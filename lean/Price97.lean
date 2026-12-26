import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Filter97.Price97
set_option maxHeartbeats 1600000

theorem splitCost (a b M w X : ℝ)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : w ≤ M)
    (h : w ≤ a+b) (hs : a^2 ≤ X) (hl : b ≤ X) :
    w^2 ≤ (4+2*M)*X := by
  have hx : 0 ≤ X := hb.trans hl
  rcases le_total w (2*a) with h₁ | h₁
  · nlinarith [mul_nonneg (hw.trans hm) hx]
  · nlinarith [mul_nonneg hw (show 0 ≤ 2*X-w by linarith),
               mul_nonneg (sub_nonneg.mpr hm) hx]

theorem initialCost (a t e m : ℝ)
    (h : |a+t| ≤ e) (h₁ : |t| ≤ m) : |a| ≤ e+m := by
  have h₂ := abs_sub (a+t) t
  rw [add_sub_cancel_right] at h₂
  linarith

theorem longPrefix (m B K H : ℝ) (hb : 1 ≤ B) (hm : 0 ≤ m)
    (h : K*H ≤ m*(B+1)) : K*H ≤ 2*m*B := by nlinarith

theorem shortPrefix (m L K H : ℝ) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hh : H ≤ L^2) (h : K*L ≤ m) : K^2*H ≤ m^2 := by
  have h₁ := mul_le_mul_of_nonneg_left hh (sq_nonneg K)
  nlinarith [mul_nonneg hk hl, mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg ((mul_nonneg hk hl).trans h) (mul_nonneg hk hl))]

theorem rowCount (C B d H : ℝ) (hc : 0 ≤ C) (hd : 0 ≤ d)
    (h : d ≤ B) (hh : H ≤ C*d*(B+d)) : H ≤ 2*C*d*(B+1) := by
  nlinarith [mul_nonneg (mul_nonneg hc hd) (sub_nonneg.mpr h), mul_nonneg hc hd]

theorem priceUnits (u p s q v d : ℝ) (h : d*v=s*q) :
    u*(p*s^2)*q^2=u*p*v^2*d^2 := by
  calc
    _ = u*p*(s*q)^2 := by ring
    _ = _ := by rw [← h]; ring

theorem squaredCorrection (a e : ℝ) :
    (1+a+e)^2-1-2*a=2*e+(a+e)^2 := by ring

#print axioms splitCost
#print axioms initialCost
#print axioms longPrefix
#print axioms shortPrefix
#print axioms rowCount
#print axioms priceUnits
#print axioms squaredCorrection

end Filter97.Price97
end
