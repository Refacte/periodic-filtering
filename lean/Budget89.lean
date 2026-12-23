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
namespace Filter89.Budget89
set_option maxHeartbeats 1200000


theorem dualMoment (x y : ℝ) :
    (1/2-(y-x)*(2-y-x)) + (1/2-(y-x)*(x+y)) = 1-2*(y-x) := by ring

theorem realize (l d p m h : ℝ)
    (hh : h*(1-d*(m-p)) = (2*l+1/2)*(m-p)/2-m) :
    let x := l+d*(h+(m-p)/4)
    let y := l+1/2+d*(h-(m-p)/4)
    (1/2-(y-x)*(x+y) = 1/4-l+d*m) ∧
    (1/2-(y-x)*(2-y-x) = l-1/4-d*p) := by
  intro x y
  unfold x y
  constructor
  · linear_combination -d * hh
  · linear_combination d * hh

theorem supports {a b v w z S H L : ℝ}
    (lo : a ≤ v) (hi : v ≤ b) (ab : a < b)
    (left : L+z*(w-a*S) ≤ H) (right : L+z*(w-b*S) ≤ H)
    (constraint : w=v*S) : L ≤ H := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ab)
  rw [constraint] at left right
  linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr lo)]

theorem linearBill (s k x y : ℝ) :
    s*(y-x)^2 + k*(y^3/3-x^3/3-x^2*(y-x)) =
    (y-x)^2*(s+k*(2*x+y)/3) := by ring

theorem tailPrice (a r g : ℝ) :
    a*(g/(1-r)) = a/(1-r)*g := by ring

theorem lastFactor {r : ℝ} (hr : r ≤ 75/1000) :
    r*(1-36/10*r) ≤ 75/1000*(73/100) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 73/100-36/10*r by linarith)]

def up (n : ℕ) : ℝ :=
  if n = 1 then 480 else if n ≤ 13 then 290 else if n ≤ 30 then 186
  else if n ≤ 45 then 156 else 131

def low (n : ℕ) : ℝ :=
  if n ≤ 30 then 205 else if n ≤ 45 then 172 else 145

theorem floors {n : ℕ} (hn : 1 ≤ n) :
    11 * up n < 10 * 530 ∧
    (2 ≤ n → 11 * up n < 10 * 320) ∧
    (14 ≤ n → 11 * up n < 10 * low n) := by
  unfold up low
  split_ifs <;> norm_num <;> omega

theorem budget {B K n : ℕ} {U L : ℝ} (hk : 2 ≤ K)
    (hn : n+1 = B+K)
    (large : 60 ≤ n → 11*U ≤ 10*L)
    (upper : n < 60 → 1000*9^n*U ≤ up n)
    (far : n < 60 → 9 ≤ K → 530 ≤ 1000*9^n*L)
    (start : n < 60 → K ≤ 8 → B = 0 → 530 ≤ 1000*9^n*L)
    (early : n < 60 → K ≤ 8 → 1 ≤ B → B ≤ 12 → 320 ≤ 1000*9^n*L)
    (late : n < 60 → K ≤ 8 → 13 ≤ B → low n ≤ 1000*9^n*L) :
    11*U ≤ 10*L := by
  by_cases h : 60 ≤ n
  · exact large h
  have hh : n < 60 := by omega
  obtain ⟨a,b,c⟩ := floors (n := n) (by omega)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<1000*9^n by positivity)
  have u := upper hh
  by_cases H : 9 ≤ K
  · linarith only [far hh H,a,u]
  have H' : K ≤ 8 := by omega
  by_cases Z : B = 0
  · linarith only [start hh H' Z,a,u]
  by_cases A : B ≤ 12
  · have b' := b (by omega)
    have v := early hh H' (by omega) A
    linarith only [b',u,v]
  have c' := c (by omega)
  have v := late hh H' (by omega)
  linarith only [c',u,v]

#print axioms dualMoment
#print axioms realize
#print axioms supports
#print axioms linearBill
#print axioms tailPrice
#print axioms lastFactor
#print axioms floors
#print axioms budget

end Filter89.Budget89
end
