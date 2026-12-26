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
namespace Filter103.Transport103
set_option maxHeartbeats 2000000

theorem cancelLinear (a b c d u v y z : ℝ)
    (h1 : a*u + b*v = y) (h2 : c*u+d*v=z) :
    (a*d-c*b)*v = a*z-c*y := by
  linear_combination a*h2-c*h1

theorem eliminate (a c da db t : ℝ) (ha : a ≠ 0)
    (h : a*t+da=0) : c*t+db=db-c/a*da := by
  field_simp
  linear_combination c*h

theorem foldDerivative (fy ft u v fh : ℝ) (hy : fy ≠ 0)
    (ht : ft=0) (h : fy*u+ft*v+fh=0) :
    u = -fh/fy := by
  field_simp
  linear_combination h-v*ht

theorem stationaryDistance (d a b : ℝ) (hd : 2 ≤ d) (h : a=d*b) :
    2*|b| ≤ |a| := by
  rw [h,abs_mul,abs_of_pos (show 0<d by linarith)]
  exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

theorem stationaryValue (d v m : ℝ) (h : |v-m| ≤ d^2) (h₁ : d^2 < v) : 0<m := by
  linarith [le_abs_self (v-m)]

theorem adjointStep (x y a b c d p q r s : ℝ) :
    x*(a*p+b*q+r)+y*(c*p+d*q+s)=
    (x*a+y*c)*p+(x*b+y*d)*q+(x*r+y*s) := by ring

theorem telescope (z a b : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, z i ≤ a i + z (i+1))
    (hb : ∀ i < n, a i ≤ b i) :
    z 0 ≤ (∑ i ∈ range n, b i) + z n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have q := ih (fun i hi => h i (by omega)) (fun i hi => hb i (by omega))
    linarith [h n (by omega),hb n (by omega)]

theorem scaledTransport (w d r : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ d i)
    (g : ℕ → ℝ) (h : ∀ i < n, d i ≤ g i*d (i+1)+r i)
    (h₁ : ∀ i < n, w i*g i ≤ w (i+1)) :
    w 0*d 0 ≤ (∑ i ∈ range n, w i*r i)+w n*d n := by
  apply telescope (fun i => w i*d i) (fun i => w i*r i) (fun i => w i*r i) n
  · intro i hi
    have p := mul_le_mul_of_nonneg_left (h i hi) (hw i)
    have q := mul_le_mul_of_nonneg_right (h₁ i hi) (hd (i+1))
    linarith
  · exact fun i hi => le_rfl

#print axioms cancelLinear
#print axioms eliminate
#print axioms foldDerivative
#print axioms stationaryDistance
#print axioms stationaryValue
#print axioms adjointStep
#print axioms telescope
#print axioms scaledTransport

end Filter103.Transport103
end
