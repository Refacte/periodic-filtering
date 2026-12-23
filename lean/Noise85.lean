import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter85.Noise85
set_option maxHeartbeats 1200000

theorem traces :
    (-(1:ℝ)/16^2 = -1/256) ∧
    (1/2 - 2*(1-15/16:ℝ)=3/8) ∧
    (-1/256+3/8+1/2-(1-1/44:ℝ)^2+(1-125/176)^2=0) ∧
    (3/8+1-2*(1-1/44:ℝ)+2*(1-125/176)=0) := by norm_num

theorem reward :
    -1/256+3/16+1/6-(1-1/44:ℝ)^3/3+(1-125/176)^3/3=2129/45056 ∧
    (2129/45056:ℝ)-(1-15/16)^3/3=797/16896 ∧
    (1/12:ℝ)-797/16896=611/16896 := by norm_num

theorem propagation {a b c d : ℝ} (ha : a ≤ 1/2^46)
    (hb : b^2 ≤ 4*a) (hc : c^2 ≤ 4*b) (hd : d^2 ≤ 4*c) :
    b ≤ 1/2^22 ∧ d ≤ 1/16 := by
  have b1 : b ≤ 1/2^22 := by nlinarith
  have c1 : c ≤ 1/2^10 := by nlinarith
  exact ⟨b1, by nlinarith⟩

theorem slowTail {l : ℝ} (h : l ≤ 1/2^96) :
    611/16896+1/2^23-(21/512)*(1-3*l)+9*l < -1/256 := by linarith

theorem threshold : 133*((87:ℝ)/100)^40-190*(87/100)^34+60*(87/100)^19-3 > 0 := by
  norm_num

theorem polynomial (z : ℝ) :
    200*(19/20*z^20*(3/10+7/10*z^20-z^14) - 3/10*(1/20+19/20*z^20-z^19)) =
    133*z^40-190*z^34+60*z^19-3 := by ring

theorem positiveFaces : (1-(3:ℝ)/10)^2+(7/10)^2 < 1 ∧
    (1-(7:ℝ)/10)^2+(19/20)^2 < 1 := by norm_num

theorem switchLoss {a b q p d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1/2 ≤ a+b)
    (he : a*b ≤ p/2) (hd : q ≤ min a b) (hp : p ≤ d/2) :
    q ≤ d := by
  have f := min_le_left a b
  have g := min_le_right a b
  rcases le_total a b with u|u
  · nlinarith [mul_le_mul_of_nonneg_left (show 1/4 ≤ b by linarith) ha]
  · nlinarith [mul_le_mul_of_nonneg_right (show 1/4 ≤ a by linarith) hb]

#print axioms traces
#print axioms reward
#print axioms propagation
#print axioms slowTail
#print axioms threshold
#print axioms polynomial
#print axioms positiveFaces
#print axioms switchLoss

end Filter85.Noise85
end
