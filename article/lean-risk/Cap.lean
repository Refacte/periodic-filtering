import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
namespace Periodic.Cap
noncomputable section

def height (p left right : ℝ) := min ((3/32:ℝ)*p) (min (left/2) (right/2))
def tail (p M : ℕ → ℝ) (j : ℕ) := height (p j) (M (j-1)) (M (j+1))
def tap (p M : ℕ → ℝ) (j : ℕ) :=
  M j + 2 * tail p M j - tail p M (j-1) - tail p M (j+1)

theorem nonneg {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ height p a b := by
  unfold height
  apply le_min
  · linarith
  exact le_min (by linarith) (by linarith)

theorem capped {p a b : ℝ} (ha : 3*p ≤ 16*a) (hb : 3*p ≤ 16*b) :
    height p a b = (3/32:ℝ)*p := by
  exact min_eq_left (le_min (by linarith) (by linarith))

theorem positive_taps {p M : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, 0 ≤ M i)
    (j : ℕ) : 0 ≤ tap p M (j+1) := by
  have u : tail p M j ≤ M (j+1)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have v : tail p M (j+2) ≤ M (j+1)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have w : 0 ≤ tail p M (j+1) := nonneg (hp _) (hm _) (hm _)
  unfold tap
  rw [Nat.add_sub_cancel]
  linarith

theorem bank {ι : Type*} (s : Finset ι) (p M : ι → ℕ → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hm : ∀ i j, 0 ≤ M i j)
    (j : ℕ) : 0 ≤ ∑ i ∈ s, tap (p i) (M i) (j+1) :=
  sum_nonneg fun i _ => positive_taps (hp i) (hm i) j

theorem scale {r : ℝ} (hr : 0 ≤ r) (p a b : ℝ) :
    height (r*p) (r*a) (r*b) = r*height p a b := by
  unfold height
  rw [show 3/32*(r*p) = r*(3/32*p) by ring, mul_div_assoc, mul_div_assoc]
  rw [mul_min_of_nonneg _ _ hr, mul_min_of_nonneg _ _ hr]

theorem geometric {r : ℝ} (hr : 0 ≤ r) (p M : ℕ → ℝ) (N : ℕ)
    (hp : ∀ j ≥ N, p (j+1) = r*p j) (hm : ∀ j ≥ N, M (j+1) = r*M j)
    (j : ℕ) (hj : N+2 ≤ j) : tap p M (j+1) = r * tap p M j := by
  have aux (i : ℕ) (hi : N+1 ≤ i) : tail p M (i+1) = r*tail p M i := by
    unfold tail
    rw [hp i (by omega), Nat.add_sub_cancel, hm (i+1) (by omega)]
    have h : M i = r*M (i-1) := by
      have x := hm (i-1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at x
    rw [h,scale hr]
  unfold tap
  have h : tail p M j = r * tail p M (j-1) := by
    have x := aux (j-1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at x
  rw [hm j (by omega),Nat.add_sub_cancel, aux (j+1) (by omega),aux j (by omega),h]
  ring

/-- A tail replacement comparing a smaller interior region with a shell. -/
theorem absorb {c C z next e : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : c * next ≤ C * (z - next) + e) :
    next ≤ (C/(c+C))*z + e/(c+C) := by
  have hpos : 0 < c+C := by linarith
  rw [div_mul_eq_mul_div, ← add_div,le_div_iff₀ hpos]
  linarith

theorem iterate {a b θ e : ℝ} (Z : ℕ → ℝ) (hθ : 0 ≤ θ) (ha : Z 0 ≤ a+b)
    (he : θ*b+e ≤ b) (n : ℕ)
    (hstep : ∀ i < n, Z (i+1) ≤ θ*Z i + e) :
    Z n ≤ θ^n*a + b := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (ih (fun i hi => hstep i (by omega))) hθ
    rw [pow_succ]
    linarith [hstep n (by omega)]

theorem cancel (a v : ℕ → ℝ) (l n : ℕ) :
    ∑ j ∈ range n, (a (l+j)*v (l+j) - a (l+j+1)*v (l+j+1)) =
      a l*v l - a (l+n)*v (l+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,← Nat.add_assoc]
    ring

#print axioms nonneg
#print axioms capped
#print axioms positive_taps
#print axioms bank
#print axioms scale
#print axioms geometric
#print axioms absorb
#print axioms iterate
#print axioms cancel
end
end Periodic.Cap
