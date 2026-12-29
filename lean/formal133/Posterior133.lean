import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace Filter133.Posterior

theorem projected (D p u : ℕ → ℝ) (n : ℕ)
    (h : ∀ j < n, p j * D j ≤ 2*(p j*u j) + p (j+1)*D (j+1)) :
    p 0 * D 0 ≤ 2*(∑ j ∈ range n, p j*u j) + p n*D n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem terminal (D p u : ℕ → ℝ) (n : ℕ) (t w : ℝ)
    (ha : p 0 = 1) (hn : 0 ≤ p n)
    (h : ∀ j < n, p j * D j ≤ 2*(p j*u j) + p (j+1)*D (j+1))
    (hM : D n ≤ 4*u n) (ht : t ≤ 9*D 0+w) :
    t ≤ 9*(4*(p n*u n)+2*(∑ j ∈ range n, p j*u j))+w := by
  have h₀ := projected D p u n h
  rw [ha, one_mul] at h₀
  linarith [mul_le_mul_of_nonneg_left hM hn]

theorem feedback {E v j t z g : ℝ} (hE : 0 ≤ E) (hg : g ≤ 1/10^6)
    (hv : 0 ≤ v) (hv' : v ≤ E+g*v) (hj : j ≤ t+g*v)
    (hz : z ≤ 88000*j + 220*v) : z ≤ 88000*t + 221*E := by
  linarith [mul_le_mul_of_nonneg_right hg hv]

theorem tolerance {x e w t E f o : ℝ}
    (he : 0 ≤ e) (hw : 0 ≤ w) (ho : o ≤ e) (hf : f ≤ e)
    (ht : t ≤ 333936*e+w) (hE : E = max (max o f) t)
    (hx : x ≤ 77000000*o + 88000*t + 4008/1000*f + 221*E) :
    x ≤ 77000000*e + 88221*(333936*e+w) + 4008/1000*e := by
  have hE' : E ≤ 333936*e+w := by
    rw [hE]
    exact max_le (max_le (by linarith) (by linarith)) ht
  linarith

theorem small_energy {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 707/1000)
    (he : |x-y| ≤ 131/10^28) : x^2 < 4095/8192 := by
  have hh : x ≤ 70701/100000 := by linarith [le_abs_self (x-y)]
  nlinarith

#print axioms projected
#print axioms terminal
#print axioms feedback
#print axioms tolerance
#print axioms small_energy
end Filter133.Posterior
