import CriticalDegree
import CriticalChains
import Mathlib.Algebra.BigOperators.Intervals
namespace Periodic.CriticalTriangle
open CriticalDegree CriticalChains Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {p : ℕ → ℝ} {m n i : ℕ}

def poly (p : ℕ → ℝ) (m : ℕ) (x : ℝ) := ∑ i ∈ range (m+1), p i*x^i

def piece (p : ℕ → ℝ) (x : ℝ) (i j : ℕ) : ℝ :=
  p i*x^i * ((x/2)^(j+1) * (i.choose (j+1) : ℝ))

def trunc (m : ℕ) (x : ℝ) := ∑ n ∈ range (m+1), source n * x^(n+1)

theorem diagonal (hp : Recurrence p m) (hn : n ≤ m) :
    (∑ i ∈ range (n+1), term p n i) = source n := by
  by_cases hz : n = 0
  · subst n
    simp [source, term, hp.zero]
  have hr := hp.step n (by omega) hn
  have h : (0:ℝ) < n := by positivity
  field_simp at hr
  rw [sum_range_succ, show term p n n = p n * n * (1/2:ℝ) by
      simp [term, show n+1-n = 1 by omega]]
  linarith only [hr]

theorem triangle (hp : Recurrence p m) (x : ℝ) :
    trunc m x = ∑ i ∈ range (m+1), ∑ j ∈ range (m+1-i), piece p x i j := by
  unfold trunc
  rw [← sum_range_diag_flip]
  apply sum_congr rfl
  intro n hn
  rw [← diagonal hp (Nat.le_of_lt_succ (mem_range.mp hn)), sum_mul]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  unfold term piece
  rw [show n+1-i = n-i+1 by omega, show x/2 = x*((1:ℝ)/2) by ring, mul_pow,
    show x^(n+1) = x^i*x^(n-i+1) by rw [← pow_add]; congr 1; omega]
  ring

theorem row (p : ℕ → ℝ) (x : ℝ) (hi : i ≤ m) :
    p i * F x ^ i - p i*x^i = ∑ j ∈ range (m+1), piece p x i j := by
  have he : F x = x*(x/2+1) := by unfold F; ring
  rw [he, mul_pow, add_pow, ← mul_assoc, sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
  have e : (∑ j ∈ range i, piece p x i j) = ∑ j ∈ range (m+1), piece p x i j := by
    apply sum_subset (range_mono (by omega : i ≤ m+1))
    intro j _ hj
    simp only [mem_range] at hj
    simp [piece, Nat.choose_eq_zero_of_lt (show i < j+1 by omega)]
  rw [← e, mul_add, mul_one, add_sub_cancel_right, mul_sum]
  rfl

theorem difference (p : ℕ → ℝ) (x : ℝ) (m : ℕ) :
    poly p m (F x) - poly p m x = ∑ i ∈ range (m+1), ∑ j ∈ range (m+1), piece p x i j := by
  unfold poly
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  exact fun i hi => row p x (Nat.le_of_lt_succ (mem_range.mp hi))

#print axioms diagonal
#print axioms triangle
#print axioms row
#print axioms difference
end
end Periodic.CriticalTriangle

