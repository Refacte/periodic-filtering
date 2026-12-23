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
namespace Filter84.Ages84
set_option maxHeartbeats 1200000

open Finset

/-- A run of approximate edge signs bounds the drift on every subinterval. -/
theorem drift (x : ℕ → ℝ) (e : ℝ) (a : ℕ) (n : ℕ)
    (h : ∀ j < n, x (a+j) ≤ x (a+j+1) + e) :
    x a ≤ x (a+n) + (n:ℝ)*e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx := ih (fun j hj => h j (by omega))
    have hy := h n (by omega)
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith

theorem positiveLabel {x y δ : ℝ} (h : -δ/2 ≤ y) (g : y ≤ x+δ/2) :
    -δ ≤ x := by linarith

theorem negativeLabel {x y δ : ℝ} (h : y ≤ δ/2) (g : x ≤ y+δ/2) :
    x ≤ δ := by linarith

theorem reversedBracket {a x b δ : ℝ} (ha : -δ/2 ≤ a) (hb : b ≤ δ/2)
    (hax : a ≤ x+δ/2) (hxb : x ≤ b+δ/2) : |x| ≤ δ := by
  rw [abs_le]; constructor <;> linarith

theorem rescale {x q d : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hd : 0 ≤ d)
    (hx : -d ≤ x) : -d ≤ q*x := by
  nlinarith [mul_le_mul_of_nonneg_left hx hq]

theorem edge (b r : ℝ) (n : ℕ) :
    b*r^(n+1)-b*r^n=b*(r-1)*r^n := by rw [pow_succ];ring

theorem accumulated {v s d : ℕ → ℝ} (n : ℕ)
    (h : ∀ j < n, |v j|-s j*v j ≤ 2*d j) :
    (∑ j ∈ range n, |v j|) - (∑ j ∈ range n, s j*v j) ≤
       2*∑ j ∈ range n, d j := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    linarith [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem costPositive {v d : ℝ} (hd : 0 ≤ d) (h : -d ≤ v) :
    |v| - v ≤ 2*d ∧ max 0 v - v ≤ d := by
  rcases le_total v 0 with hv|hv
  · rw [abs_of_nonpos hv,max_eq_left hv];constructor <;> linarith
  · rw [abs_of_nonneg hv,max_eq_right hv];constructor <;> linarith

theorem exponentLoss {x y a b e f g z : ℝ} (hy : y ≤ 1)
    (he : x-a ≤ e) (hf : y-b ≤ f)
    (ha' : a ≤ x) (hb' : b ≤ y) (hx' : x ≤ 1)
    (hg : a*b-z ≤ g) : x*y-z ≤ e+f+g := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr (le_trans ha' hx'))]

theorem geomDifference {x y : ℝ} (hx : x < 1) (hy : y < 1) :
    1/(1-y) - 1/(1-x) = (y-x)/((1-x)*(1-y)) := by
  have h := sub_pos.mpr hx
  have k := sub_pos.mpr hy
  field_simp
  ring

#print axioms drift
#print axioms positiveLabel
#print axioms negativeLabel
#print axioms reversedBracket
#print axioms rescale
#print axioms edge
#print axioms accumulated
#print axioms costPositive
#print axioms exponentLoss
#print axioms geomDifference

end Filter84.Ages84
end
