import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter89.Rates89
set_option maxHeartbeats 1200000

/-- Section 141 after division by the positive integral P. Here u = Q/P. -/
def num (s u : ℝ) : ℝ := (3+5*s)*u-s^2*(3*s+5)
def den (s u : ℝ) : ℝ := (1+2*s)*u+s*(2+s)

theorem lowerIdentity (s u : ℝ) :
    num s u - (1-s)*den s u = 2*(1+s)^2*(u-s) := by
  unfold num den
  ring

theorem upperIdentity (s u : ℝ) :
    3*(1-s)*den s u - num s u = 2*s*((1+3*s)*(1-u)+2*(1-s)) := by
  unfold num den
  ring

theorem ratioBounds {s u : ℝ} (hs : 0 < s) (hu : s ≤ u) (ht : u ≤ 1) :
    1-s ≤ num s u / den s u ∧ num s u / den s u ≤ 3*(1-s) := by
  have hu' := lt_of_lt_of_le hs hu
  have hd : 0 < den s u := by unfold den; positivity
  have h1 : 0 ≤ u-s := by linarith
  have h2 : 0 ≤ 1-u := by linarith
  have h3 : 0 ≤ 1-s := by linarith
  constructor
  · apply (le_div_iff₀ hd).mpr
    apply sub_nonneg.mp
    rw [lowerIdentity]
    positivity
  · apply (div_le_iff₀ hd).mpr
    apply sub_nonneg.mp
    rw [upperIdentity]
    positivity

theorem gapBounds {s u : ℝ} (hs : 0 < s) (hu : s ≤ u) (ht : u ≤ 1) :
    (1-s)^2/(3*s) ≤ (1-s)/(3*s)*(num s u / den s u) ∧
    (1-s)/(3*s)*(num s u / den s u) ≤ (1-s)^2/s := by
  obtain ⟨h1,h2⟩ := ratioBounds hs hu ht
  have ha : 0 ≤ 1-s := by linarith
  have hb : 0 ≤ (1-s)/(3*s) := by positivity
  constructor
  · convert mul_le_mul_of_nonneg_left h1 hb using 1
    ring
  · convert mul_le_mul_of_nonneg_left h2 hb using 1
    ring

/-- The rate factor has slightly tighter bounds than the estimates of Section 141. -/
theorem quadraticGap {s u a : ℝ} (hs : 7/10 ≤ s) (hu : s ≤ u) (ht : u ≤ 1)
    (ha : 0 < a) (hl : 35/100*a ≤ 1-s) (hr : 1-s ≤ a/2) :
    4/100*a^2 < (1-s)/(3*s)*(num s u / den s u) ∧
    (1-s)/(3*s)*(num s u / den s u) < 36/100*a^2 := by
  have hsp : 0 < s := by linarith
  obtain ⟨h1,h2⟩ := gapBounds hsp hu ht
  have hlo : (35/100*a)^2 ≤ (1-s)^2 := by nlinarith
  have hhi : (1-s)^2 ≤ (a/2)^2 := by nlinarith
  have hq : 0 < a^2 := by positivity
  constructor
  · refine lt_of_lt_of_le ?_ h1
    apply (lt_div_iff₀ (by positivity : 0 < 3*s)).mpr
    linarith only [hlo, hq, mul_le_mul_of_nonneg_left (hu.trans ht) hq.le]
  · refine lt_of_le_of_lt h2 ?_
    apply (div_lt_iff₀ hsp).mpr
    linarith only [hhi, hq, mul_le_mul_of_nonneg_left hs hq.le]

/-- The exact price of the first n+1 damped blocks, including the last boundary. -/
theorem dampedEnergy (t X : ℝ) (n : ℕ) :
    t^2*X + (∑ j ∈ Finset.range n, t^(j+1)*(1-t)^2*X) =
      t*X-t^(n+1)*(1-t)*X := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ t (n+1)]
    ring

/-- The optimal multiplier in this damper class is 1-t. -/
theorem dampedOptimum (t b : ℝ) :
    (1-t)*(b-1)^2+t*b^2 = t*(1-t)+(b-(1-t))^2 := by ring

theorem adjacentMask {v x y z : ℝ} (h : y-z = v*(x-y)) :
    v*x-(1+v)*y+z=0 := by linear_combination -h

theorem adjacentContrast {v b c : ℝ} (hv : 99999/100000 ≤ v)
    (hb : 32/100 ≤ b) (hc : 0 ≤ c) :
    163/100 < v+(1+v)*b+c := by nlinarith

/-- Three weighted sites suffice when two copies of the first difference overlap. -/
theorem adjacentBound (x y z : ℝ) {v r : ℝ}
    (hv : 99999/100000 ≤ v) (hw : v ≤ 100001/100000) (hr : 4/5 ≤ r) :
    (v*x-(1+v)*y+z)^2 ≤ 8*(x^2+r*y^2+r^2*z^2) := by
  have h : v^2+5/4*(1+v)^2+25/16 ≤ 8 := by nlinarith
  have hq : (4/5 : ℝ)^2 ≤ r^2 := by nlinarith
  let u := (v*x-(1+v)*y+z)/8
  have h1 : 2*u*(v*x-(1+v)*y+z) ≤
      (x^2+r*y^2+r^2*z^2)+8*u^2 := by
    linarith only [sq_nonneg (x-v*u), sq_nonneg (y+5/4*(1+v)*u),
      sq_nonneg (z-25/16*u), mul_le_mul_of_nonneg_right h (sq_nonneg u),
      mul_le_mul_of_nonneg_right hr (sq_nonneg y),
      mul_le_mul_of_nonneg_right hq (sq_nonneg z)]
  unfold u at h1
  linarith only [h1]

theorem adjacentPrice {r x y z v E : ℝ}
    (hv : 99999/100000 ≤ v) (hw : v ≤ 100001/100000)
    (hr : 4/5 ≤ r) (ht : r ≤ 1)
    (hc : (163/100)^2 ≤ (v*x-(1+v)*y+z)^2)
    (he : 994/1000*(32/100)*(x^2+r*y^2+r^2*z^2) ≤ E) :
    1/10*r < E := by
  linarith only [he, ht, hc, adjacentBound x y z hv hw hr]

theorem upperFactor :
    (1006/1000 : ℝ)*(162/100)*(3/2)^2/(1-(34/100)^2) < 43/10 ∧
    (43/10 : ℝ)*(53/10)*66*(18/100)^2 < 49 := by norm_num

/-- The denominator bound including two-step delays at the lower test rate. -/
theorem denominatorTwo {r : ℝ} (hr : 88/100 ≤ r) (ht : r ≤ 1) :
    (1+1/r)*(1+(100001/100000 : ℝ)^2*r^2) ≤ 40001/10000 := by
  have hp : 0 < r := by linarith
  have h : 0 ≤ (1-r)*(r^2+2*r-1) := by
    apply mul_nonneg (by linarith)
    nlinarith
  have hq : r^2 ≤ r := by nlinarith
  have hc : r^3 ≤ r := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hq hp.le).trans (by nlinarith)
  field_simp
  linarith

theorem fourSitePrice {g t p E : ℝ} (hg : 113/100 ≤ g) (ht : 0 < t)
    (hp : t*g^2 ≤ 40001/10000*p) (he : 994/1000*(32/100)*p ≤ E) :
    1/10*t < E := by
  have hq : (113/100 : ℝ)^2 ≤ g^2 := by nlinarith
  linarith only [hp,he,ht,mul_le_mul_of_nonneg_left hq ht.le]

theorem separatedGrowth {c : ℝ} (hc : 0 < c) (n : ℕ)
    (base : c*(87+10*(n : ℝ)) < 87*(18/10000)*9^n)
    (d : ℕ) (hd : n ≤ d) :
    c*(87+10*(d : ℝ)) < 87*(18/10000)*9^d := by
  induction d, hd using Nat.le_induction with
  | base => exact base
  | succ j _ ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith only [ih, hc, mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) j)]

theorem separatedFive (d : ℕ) (hd : 5 ≤ d) :
    (1:ℝ) < 18/10000/67*9^d*(87/(87+10*(d : ℝ))) := by
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [separatedGrowth (c := 67) (by norm_num) 5 (by norm_num) d hd]

theorem separatedSix (d : ℕ) (hd : 6 ≤ d) :
    (8:ℝ) < 18/10000/67*9^d*(87/(87+10*(d : ℝ))) := by
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [separatedGrowth (c := 8*67) (by norm_num) 6 (by norm_num) d hd]

/-- Two predecessor lengths are needed for the last possibly unpriced negative tap. -/
theorem twoBack {a b c : ℝ} (hab : b^2 ≤ 2*a) (hbc : c^2 ≤ 2*b) :
    c^4/8 ≤ a := by
  have hc : (c^2)^2 ≤ (2*b)^2 := by nlinarith
  linarith

#print axioms denominatorTwo
#print axioms fourSitePrice
#print axioms separatedGrowth
#print axioms separatedFive
#print axioms separatedSix
#print axioms twoBack
#print axioms lowerIdentity
#print axioms upperIdentity
#print axioms ratioBounds
#print axioms gapBounds
#print axioms quadraticGap
#print axioms dampedEnergy
#print axioms dampedOptimum
#print axioms adjacentMask
#print axioms adjacentContrast
#print axioms adjacentBound
#print axioms adjacentPrice
#print axioms upperFactor

end Filter89.Rates89
end
