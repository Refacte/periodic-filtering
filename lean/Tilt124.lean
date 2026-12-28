import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Filter124.Tilt
open Finset

-- The integrand sign after subtracting the largest allowed slope.
theorem signed_product (a b x y L s t : ℝ)
    (hq : b-a ≤ L*(y-x)) (hs : t ≤ s) :
    0 ≤ (s-t)*((a-L*x)-(b-L*y)) :=
  mul_nonneg (by linarith) (by linarith)

-- A finite probability version of the ordered change of density.
theorem compare {ι : Type*} (I : Finset ι) (p f g : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i)
    (hs : ∑ i ∈ I, p i = 1)
    (h : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ (f i-f j)*(g i-g j)) :
    (∑ i ∈ I, p i*f i) * (∑ i ∈ I, p i*g i) ≤ ∑ i ∈ I, p i*f i*g i := by
  have hn : 0 ≤ ∑ i ∈ I, ∑ j ∈ I,
      ((p i*f i*g i)*p j + p i*(p j*f j*g j) -
      (p i*f i)*(p j*g j) - (p i*g i)*(p j*f j)) := by
    apply sum_nonneg
    intro i hi
    apply sum_nonneg
    intro j hj
    convert mul_nonneg (mul_nonneg (hp i hi) (hp j hj)) (h i hi j hj) using 1
    ring
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hs] at hn
  linarith

theorem one_step (z w r a b c L : ℝ) (hr : 1 ≤ r) (hz : -a ≤ z)
    (h : w-r*z ≥ -(b+c)) (hh : (r-1)*a+b+c ≤ L)
     : -L ≤ w-z := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ z+a by linarith)]

theorem propagate (z : ℕ → ℝ) (L : ℝ) (h0 : 0 ≤ z 0)
    (step : ∀ n : ℕ, -(n : ℝ)*L ≤ z n → -L ≤ z (n+1)-z n) :
    ∀ n : ℕ, -L ≤ z (n+1)-z n := by
  have claim : ∀ n : ℕ, -(n : ℝ)*L ≤ z n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [step n ih]
  exact fun n => step n (claim n)

theorem failure (p r y x z a t b : ℝ) (hp : 0 < p)
    (h : y-t ≥ x-z-b) (ha : p*y ≤ -a) (hr : p*r = a) :
    x+r-b ≤ z-t := by
  have hh : y ≤ -r := by apply le_of_mul_le_mul_left _ hp; linarith
  linarith

#print axioms signed_product
#print axioms compare
#print axioms one_step
#print axioms propagate
#print axioms failure
end Filter124.Tilt
