import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset
namespace Filter125.Window
variable {ι : Type*}

theorem functional (I : Finset ι) (b s a : ι → ℝ) (e : ℝ)
    (h : ∀ i ∈ I, |s i - b i| ≤ e)
    (gap : e * ∑ i ∈ I, |a i| < ∑ i ∈ I, a i * b i) :
    0 < ∑ i ∈ I, a i * s i := by
  have hb : ∑ i ∈ I, a i * b i ≤ ∑ i ∈ I, (a i*s i + e*|a i|) := by
    apply sum_le_sum
    intro i hi
    have hl := mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg (a i))
    rw [← abs_mul] at hl
    linarith [(abs_le.mp hl).1]
  rw [sum_add_distrib, ← mul_sum] at hb
  linarith

theorem separation (I : Finset ι) (b s a : ι → ℝ) (e d : ℝ)
    (h : ∀ i ∈ I, |s i - b i| ≤ e)
    (hg : e < d)
    (hv : ∃ i ∈ I, a i ≠ 0)
    (hp : d * ∑ i ∈ I, |a i| ≤ ∑ i ∈ I, a i*b i) :
    0 < ∑ i ∈ I, a i*s i := by
  apply functional I b s a e h
  obtain ⟨i,hi,ha⟩ := hv
  have hpos : 0 < ∑ j ∈ I, |a j| :=
    sum_pos' (fun j _ => abs_nonneg _) ⟨i,hi,abs_pos.mpr ha⟩
  exact (mul_lt_mul_of_pos_right hg hpos).trans_le hp

theorem budget (m d r c : ℝ) (hm : 0 < m) (hc : 0 < c)
    (hd : (d+1)*r ≤ m*c/40) :
    (d+1)*r + c*m/40 < m*c/4 := by
  nlinarith [mul_pos hm hc]

#print axioms functional
#print axioms separation
#print axioms budget
end Filter125.Window
