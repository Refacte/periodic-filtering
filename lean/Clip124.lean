import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Filter124.Clip
open Finset

theorem component (g t s x : ℝ) (hx : g ≤ x+s) :
    (max (g-t) 0)^2 + 2*max (g-t) 0*(t-s) ≤ x^2 := by
  rcases le_total (g-t) 0 with h|h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg x]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (x-(g-t)), mul_nonneg h (show 0 ≤ x+s-g by linarith)]

variable {ι : Type*}
theorem bound (I : Finset ι) (g c : ι → ℝ) (w t : ℝ)
    (hc : ∀ i ∈ I, 0 ≤ c i)
    (ht : w*t = ∑ i ∈ I, c i * max (g i-t) 0)
    (s : ℝ) (x : ι → ℝ) (hx : ∀ i ∈ I, g i ≤ x i+s) :
    (w*t^2 + ∑ i ∈ I, c i * (max (g i-t) 0)^2) + w*(s-t)^2 ≤
      w*s^2 + ∑ i ∈ I, c i * (x i)^2 := by
  have ha : (∑ i ∈ I, c i * (max (g i-t) 0)^2) +
      (∑ i ∈ I, c i * max (g i-t) 0) * (2*(t-s)) ≤
      ∑ i ∈ I, c i * (x i)^2 := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    convert mul_le_mul_of_nonneg_left (component (g i) t s (x i) (hx i hi)) (hc i hi) using 1
    ring
  rw [← ht] at ha
  linarith

theorem sharp (I : Finset ι) (g c : ι → ℝ) (w t B : ℝ)
    (hw : 0 < w) (hc : ∀ i ∈ I, 0 < c i)
    (ht : w*t = ∑ i ∈ I, c i * max (g i-t) 0) :
    (∃ (s : ℝ) (x : ι → ℝ), (∀ i ∈ I, g i ≤ x i+s) ∧
       w*s^2 + ∑ i ∈ I, c i * (x i)^2 ≤ B) ↔
       w*t^2 + ∑ i ∈ I, c i * (max (g i-t) 0)^2 ≤ B := by
  constructor
  · rintro ⟨s,x,hx,hb⟩
    have h := (bound I g c w t (fun i hi => (hc i hi).le) ht s x hx).trans hb
    linarith [mul_nonneg hw.le (sq_nonneg (s-t))]
  · intro h
    refine ⟨t,fun i => max (g i-t) 0,?_,h⟩
    intro i _
    exact sub_le_iff_le_add.mp (le_max_left _ _)

theorem unique (I : Finset ι) (g c : ι → ℝ) (w t s : ℝ)
    (hw : 0 < w) (hc : ∀ i ∈ I, 0 ≤ c i)
    (ht : w*t = ∑ i ∈ I, c i * max (g i-t) 0)
    (hs : w*s = ∑ i ∈ I, c i * max (g i-s) 0) : t = s := by
  have h : ∀ a b : ℝ, a < b →
      (∑ i ∈ I, c i * max (g i-b) 0) ≤ ∑ i ∈ I, c i * max (g i-a) 0 := by
    intro a b hab
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (max_le_max (by linarith) le_rfl) (hc i hi)
  rcases lt_trichotomy t s with h1|h1|h1
  · linarith [h t s h1,mul_lt_mul_of_pos_left h1 hw]
  · exact h1
  · linarith [h s t h1,mul_lt_mul_of_pos_left h1 hw]

#print axioms component
#print axioms bound
#print axioms sharp
#print axioms unique
end Filter124.Clip
