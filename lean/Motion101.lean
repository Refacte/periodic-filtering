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
namespace Filter101.Motion101
set_option maxHeartbeats 2000000

theorem lowerEdge (m q u : ℝ) (hm : m ≥ 107/1000000)
    (hq' : q ≤ 22/1000) (hu : m ≤ q*u^2/2) :
    (98/1000)^2 < u^2 := by
  nlinarith [mul_le_mul_of_nonneg_right hq' (sq_nonneg u)]

theorem lowerLip (y : ℝ) (hy : y ≤ 0) (h : (98/1000)^2 < y^2) :
    49/10000 < -y/20 ∧ 154/10000 < -(158/1000)*y := by
  have : y < -(98/1000) := by
    by_contra! hu
    nlinarith
  constructor <;> linarith

theorem movingMinimum (x y u v m δ : ℝ) (hm : 0 < m)
    (hu : |u-v| ≤ δ) (h : m*|x-y| ≤ |u-v|) : |x-y| ≤ δ/m := by
  rw [le_div_iff₀ hm]
  linarith

theorem stationarySandwich (a b c d δ : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hbc : |b-c| ≤ δ) (had : |a-d| ≤ δ) : |a-c| ≤ δ := by
  obtain ⟨h1,h2⟩ := abs_le.mp hbc
  obtain ⟨h3,h4⟩ := abs_le.mp had
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem realBranch (x q : ℝ) (hq : 0 ≤ q)
    (h : x^2 ≤ q) : x ≤ Real.sqrt q := by
  have a := Real.sq_sqrt hq
  have b := Real.sqrt_nonneg q
  nlinarith

theorem conjugateDistance (x y a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) :
    (x-y)^2+(a-b)^2 ≤ (x-y)^2+(a+b)^2 := by nlinarith

theorem dividedDifference (p q u δ : ℝ) (hp : 0 ≤ p)
    (hq : p ≤ q) (hu : 0 < u) (h : u*p*q ≤ δ) : p^2 ≤ δ/u := by
  rw [le_div_iff₀ hu]
  nlinarith [mul_le_mul_of_nonneg_left hq (mul_nonneg hu.le hp)]

theorem minimumCrossing (left right q : ℝ) (hl : left < 155/1000000)
    (hq : 98/1000 ≤ q) (hr : right ≤ left-q*(2/1000)) :
    right < 0 := by linarith

#print axioms lowerEdge
#print axioms lowerLip
#print axioms movingMinimum
#print axioms stationarySandwich
#print axioms realBranch
#print axioms conjugateDistance
#print axioms dividedDifference
#print axioms minimumCrossing

end Filter101.Motion101
end
