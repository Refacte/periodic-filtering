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
namespace Filter86.Escape86
set_option maxHeartbeats 1200000

theorem successive {s t : ℝ} (ht : t ≤ 1) (h : 1-s^2 ≤ (1-t)^2) :
    t ≤ s^2 := by by_cases ht0 : t ≤ 0 <;> nlinarith 

theorem powerDescent (s : ℕ → ℝ) (h : ∀ i, 0 ≤ s i)
    (hs : ∀ i, s (i+1) ≤ (s i)^2) (m : ℕ) :
    s m ≤ s 0 ^ (2^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul]
    exact (hs m).trans (by nlinarith [mul_nonneg (h m) (sub_nonneg.mpr ih)])

theorem largeRight {s p H : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (hp : 0 ≤ p)
    (h : p*s*(1-s)/2 ≤ s*H) : p/4 ≤ H := by
  apply le_of_mul_le_mul_left _ hs
  nlinarith [mul_nonneg (mul_nonneg hp hs.le) (sub_nonneg.mpr hs')]

theorem forcedNegative {t H p q : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4)
    (h : p/4 ≤ H) (hH : 0 < H)
    (hk : (1-t)*H+t*q ≤ p*t*(1-t)/2) : q < -H := by
  have h1 : 0 ≤ 1-t := by linarith
  have h2 := mul_le_mul_of_nonneg_right h (mul_nonneg ht.le h1)
  have h3 := mul_nonneg (sub_nonneg.mpr ht') (mul_nonneg hH.le h1)
  apply lt_of_mul_lt_mul_left _ ht.le
  nlinarith [mul_nonneg (sub_nonneg.mpr ht') hH.le]

theorem forcedPositive {s x y : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (hx : x < 0)
    (hk : 0 < (1-s)*x+s*y) : -x < y := by
  apply lt_of_mul_lt_mul_left _ hs.le
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs') hx.le]

theorem firstSwitch {s c M : ℝ} (hc : 0 < c) (hm : 0 ≤ M)
    (h : s*c ≤ (1-s)*M) : s ≤ M/(M+c) := by
  apply (le_div_iff₀ (by linarith : 0 < M+c)).mpr
  linarith

theorem faceSlack {d : ℝ} (h : 0 < d) (h' : d ≤ 1/2) :
    d^2+(1-3*d/4)^2 < 1 := by nlinarith

theorem switchGap {s t : ℝ} (hs : 0 ≤ s) (h : s^2 ≤ 1/2)
    (w : 1-s^2 ≤ (1-t)^2) (ht' : t < 1) : t ≤ 1-s := by
  nlinarith [sq_nonneg (s-(1-t))]

theorem noConsecutiveLow {x y t f : ℝ} (hx : x ≤ 0) (hy : y ≤ 0)
    (h : 0 ≤ t) (h' : t ≤ 1) (hf : 0 < f) : (1-t)*x+t*y-f < 0 := by
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h') hx,
    mul_nonpos_of_nonneg_of_nonpos h hy]
#print axioms successive
#print axioms powerDescent
#print axioms largeRight
#print axioms forcedNegative
#print axioms forcedPositive
#print axioms firstSwitch
#print axioms faceSlack
#print axioms switchGap
#print axioms noConsecutiveLow

end Filter86.Escape86
end
