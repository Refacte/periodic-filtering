import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace Filter123.Bellman
open Finset

theorem gap (p a x y : ℝ) (h : a < p) :
    p*a/(p-a)*x^2 + p*(y-x)^2 - a*y^2 =
      ((p-a)*y-p*x)^2/(p-a) := by
  have hn : p-a ≠ 0 := (sub_pos.mpr h).ne'
  field_simp
  ring

theorem step (p a x y : ℝ) (h : a < p) :
    a*y^2 ≤ p*a/(p-a)*x^2 + p*(y-x)^2 := by
  apply sub_nonneg.mp
  rw [gap p a x y h]
  exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr h.le)

theorem equality (p a x : ℝ) (h : a < p) :
    a*(p*x/(p-a))^2 = p*a/(p-a)*x^2 + p*(p*x/(p-a)-x)^2 := by
  have hn : p-a ≠ 0 := (sub_pos.mpr h).ne'
  field_simp
  ring

theorem endpoint (p s t x : ℝ) (ht : 2*t ≤ p) (e : ℝ) (he : 0 ≤ e) :
    2*(s*x^2+t*e) ≤ 2*s*x^2+p*e := by
  linarith [mul_le_mul_of_nonneg_right ht he]

theorem budget (p a b e E : ℝ) (h : a+b ≤ p*e+E)
    (ha : 0 ≤ b) (hp : 0 < p) (he : e ≤ (289.87:ℝ)^2)
    (hs : p*289.87^2 + E < 24.2469^2) : a < 24.2469^2 := by
  linarith [mul_le_mul_of_nonneg_left he hp.le]

theorem chain (p : ℝ) (w z g : ℕ → ℝ) (n : ℕ)
    (hp : ∀ i < n, w i+g (i+1)<p)
    (hg : ∀ i < n, g i = p*(w i+g (i+1))/(p-(w i+g (i+1)))) :
    (∑ i ∈ range n, w i * z (i+1)^2) + g n*z n^2 ≤
    g 0*z 0^2 + p*∑ i ∈ range n, (z (i+1)-z i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := ih (fun i hi => hp i (by omega)) (fun i hi => hg i (by omega))
    have h1 := step p (w n+g (n+1)) (z n) (z (n+1)) (hp n (by omega))
    rw [← hg n (by omega)] at h1
    rw [sum_range_succ, sum_range_succ]
    linarith

#print axioms gap
#print axioms step
#print axioms equality
#print axioms endpoint
#print axioms budget
#print axioms chain
end Filter123.Bellman
