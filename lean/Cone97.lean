import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Filter97.Cone97
set_option maxHeartbeats 1600000

theorem chordRow (a t p x c : ℝ)
    (h : (2+c)*a-(t+p)+x*((2-c)*a+t+p)=0) :
    (2*(1+x)+c*(1-x))*a=(1-x)*(t+p) := by linarith

theorem solve (a t c e H P : ℝ)
    (hr : a=c*(t+P)) (hs : a-e*t+H*P=0) :
    (e-c)*t=(c+H)*P ∧ (c+H)*a=c*(e+H)*t := by
  constructor
  · linarith
  · nlinarith [congrArg (fun v : ℝ => c*v) hs, congrArg (fun v : ℝ => H*v) hr]

theorem coneLower (c e H : ℝ)
    (hc : 398/1000 ≤ c) (hu : c ≤ 54/100)
    (he : 1-11/1000*c ≤ c*e) (hh : H ≤ 115/100) :
    925/1000*(c+H) ≤ c*(e+H) := by
  nlinarith [mul_nonneg (show 0 ≤ 925/1000-c by linarith) (sub_nonneg.mpr hh)]

theorem coneUpperTwo (c e H : ℝ)
    (hc : 398/1000 ≤ c) (hu : c ≤ 54/100)
    (he : c*e ≤ 1+7/1000*c) (hh : -(11/1000) ≤ H) :
    c*(e+H) ≤ 26/10*(c+H) := by
  nlinarith [mul_nonneg (show 0 ≤ 26/10-c by linarith) (sub_nonneg.mpr hh)]

theorem coneUpperLater (c e H : ℝ)
    (hc : 486/1000 ≤ c) (hu : c ≤ 54/100)
    (he : c*e ≤ 1+7/1000*c) (hh : -(107/1000) ≤ H) :
    c*(e+H) ≤ 26/10*(c+H) := by
  nlinarith [mul_nonneg (show 0 ≤ 26/10-c by linarith) (sub_nonneg.mpr hh)]

theorem closeStep (a t c e H P : ℝ)
    (hc : 398/1000 ≤ c) (hu : c ≤ 54/100)
    (he : 1-11/1000*c ≤ c*e) (hh : -(107/1000) ≤ H)
    (hp : 0 < P) (hr : a=c*(t+P)) (hs : a-e*t+H*P=0) :
    0 < t ∧ c*P ≤ a := by
  have h : 0 < e-c := by
    have h₁ : 0 < c*(e-c) := by nlinarith
    by_contra! hn
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ c) hn)) h₁
  have ht : 0 < (e-c)*t := by
    rw [(solve a t c e H P hr hs).1]
    exact mul_pos (by linarith) hp
  have hpos := pos_of_mul_pos_right ht h.le
  exact ⟨hpos, by nlinarith⟩

theorem squareControl (a c A S : ℝ) (hc : 398/1000 ≤ c) (hp : 0 ≤ A)
    (ha : c*A ≤ a) (hs : S ≤ 26/10*A) : S ≤ 7*a := by nlinarith

theorem tailRatio (m : ℝ) (hm : 4 ≤ m) :
    (175/10000)*(2082/1000)*(m+2.007) <
      (9/1000)*(m+1.007)*(m+1) := by nlinarith

#print axioms chordRow
#print axioms solve
#print axioms coneLower
#print axioms coneUpperTwo
#print axioms coneUpperLater
#print axioms closeStep
#print axioms squareControl
#print axioms tailRatio

end Filter97.Cone97
end
