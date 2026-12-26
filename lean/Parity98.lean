import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Filter98.Parity98
set_option maxHeartbeats 1600000

theorem excessPower (j l i b p : ℕ)
    (h : p < j+l+i+b) (he : (j+l+i+b)%2 = p%2) :
    1 ≤ (j+l+i+b-p)/2 ∧ 2*((j+l+i+b-p)/2)+p = j+l+i+b := by omega

theorem pair (a t b k e : ℝ) :
    (e*a+e^2*b)*(e*t+e^2*k) =
    e^2*(a*t)+e^3*(a*k+b*t)+e^4*(b*k) := by ring

theorem properContraction (m n : ℕ) (p cube tail : ℕ → ℝ)
    (ht : tail 0 = 0) (ht' : ∀ i, 0 ≤ tail i)
    (hc : ∀ i < n, cube i ≤ 8*(m:ℝ)*p i) :
    (∑ i ∈ range (n+1), cube i * tail (n-i)) ≤
    8*(m:ℝ)*∑ i ∈ range (n+1), p i * tail (n-i) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc]
  by_cases h : i < n
  · exact mul_le_mul_of_nonneg_right (hc i h) (ht' _)
  · have z : n-i = 0 := by omega
    simp [z,ht]

theorem iterateContraction (f : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ i, f (i+1) ≤ a*f i) (e : ℝ) (he : 0 ≤ e) (n : ℕ) :
    e^n*f n ≤ (e*a)^n*f 0 := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',pow_succ' (e*a)]
    calc
      _ ≤ e*e^i*(a*f i) := mul_le_mul_of_nonneg_left (h i) (by positivity)
      _ = e*a*(e^i*f i) := by ring
      _ ≤ e*a*((e*a)^i*f 0) := mul_le_mul_of_nonneg_left ih (mul_nonneg he ha)
      _ = _ := by ring

theorem cubicClosure (q p m : ℝ) (hm : 0 < m) (hq : 0 < q)
    (h : 18/100*q ≤ m*p) : 0 < p ∧ q ≤ 8*m*p := by
  constructor
  · by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos hm.le hh
    linarith
  · linarith

theorem cubicGrouping (a b p k f g h : ℝ) :
    f*(a*k+b*p)+2*g*a*b+2*h*p*k =
      (f*a+2*h*p)*k+(f*p+2*g*a)*b := by ring

theorem simpleRoot (u b r : ℝ) (h : b*u-r*u^2=1) :
    (1-u)*(1-r*u) = u*(b-1-r) := by linarith
#print axioms excessPower
#print axioms pair
#print axioms properContraction
#print axioms iterateContraction
#print axioms cubicClosure
#print axioms cubicGrouping
#print axioms simpleRoot

end Filter98.Parity98
end
