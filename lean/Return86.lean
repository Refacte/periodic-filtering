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
namespace Filter86.Return86
set_option maxHeartbeats 1200000

theorem gapSquare {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : (1-t)^2 = 1-s^2) : 1-s ≤ (1-t)^2 := by nlinarith

theorem gapPower (s : ℕ → ℝ) (h : ∀ i, 0 ≤ s i) (k : ∀ i, s i ≤ 1)
    (g : ∀ i, (1-s (i+1))^2 = 1-(s i)^2) (m : ℕ) :
    1-s 0 ≤ (1-s m)^(2^m) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_mul]
    exact ih.trans (pow_le_pow_left₀ (sub_nonneg.mpr (k n))
      (gapSquare (h n) (k n) (g n)) _)

theorem stop (s : ℕ → ℝ) (h : ∀ i, 0 ≤ s i) (k : ∀ i, s i ≤ 1)
    (g : ∀ i, (1-s (i+1))^2 = 1-(s i)^2) (m : ℕ)
    (seed : (1/2:ℝ)^(2^m) ≤ 1-s 0) : s m ≤ 1/2 := by
  by_contra! e
  have strict : (1-s m)^(2^m) < (1/2:ℝ)^(2^m) :=
    pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr (k m)) (by positivity)
  exact (not_le.mpr strict) (seed.trans (gapPower s h k g m))

theorem stepSeed {s w c : ℝ} (hw : 0 < w) (hc : 0 < c)
    (h : s*c ≤ (1-s)*(4*w)) : 1/(1+4*w/c) ≤ 1-s := by
  field_simp
  linarith

theorem ceilingSeed {r d : ℝ} (hr : 1/3 < r) (h : d*(1+r)=r) :
    1/8 < d/2 := by
  by_contra! a
  nlinarith

theorem commonFace {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) :
    (5*d/4)^2+(1-d)^2 < 1 := by nlinarith

theorem jump {a b c x y z : ℝ} :
    (a-b*2+c)+2*b*y-a*x-c*z = a*(1-x)-2*b*(1-y)+c*(1-z) := by ring

theorem rightDerivativeBound {r s d b n : ℝ} (hd : 0 < d)
    (upper : s ≤ r+d*b) (lower : r+d*n ≤ s) :
    n ≤ (s-r)/d ∧ (s-r)/d ≤ b := by
  constructor
  · apply (le_div_iff₀ hd).mpr; linarith
  · apply (div_le_iff₀ hd).mpr; linarith
#print axioms gapSquare
#print axioms gapPower
#print axioms stop
#print axioms stepSeed
#print axioms ceilingSeed
#print axioms commonFace
#print axioms jump
#print axioms rightDerivativeBound

end Filter86.Return86
end
