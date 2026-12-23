import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter88.Dual88
set_option maxHeartbeats 1200000

theorem sweepStep {p : ℝ} (hp : 0 < p) (x y k a b z : ℝ) :
    p*x^2 + 2*k*x*y + a*y^2 - 2*z*(b*x) + z^2*(b^2/p) =
      p*(x+(k*y-z*b)/p)^2 + (a-k*k/p)*y^2 + 2*z*(k*b/p)*y := by
  field_simp
  ring

theorem sweepBound (n : ℕ) (a f p g x : ℕ → ℝ) (k z : ℝ)
    (hp : ∀ i ≤ n, 0 < p i) (pa : p 0 = a 0) (gf : g 0 = f 0)
    (pp : ∀ i < n, p (i+1) = a (i+1) - k*k / p i)
    (gg : ∀ i < n, g (i+1) = f (i+1) - k*g i / p i) :
    p n * (x n)^2 - 2*z*g n*x n ≤
      (∑ i ∈ Finset.range (n+1), (a i*(x i)^2 - 2*z*f i*x i)) +
      (∑ i ∈ Finset.range n, (2*k*x i*x (i+1) + z^2*((g i)^2 / p i))) := by
  induction n with
  | zero => simp [pa, gf]
  | succ n ih =>
    have h := ih (fun i hi => hp i (Nat.le.step hi))
      (fun i hi => pp i (Nat.lt_succ_of_lt hi)) (fun i hi => gg i (Nat.lt_succ_of_lt hi))
    have hq := mul_nonneg (hp n (Nat.le_succ n)).le
      (sq_nonneg (x n+(k*x (n+1)-z*g n)/p n))
    have he := sweepStep (hp n (Nat.le_succ n)) (x n) (x (n+1)) k (a (n+1)) (g n) z
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => 2*k*x i*x (i+1) +
      z^2*((g i)^2/p i)), pp n (Nat.lt_succ_self n), gg n (Nat.lt_succ_self n)]
    linarith only [h, he, hq]

theorem priceBound (n : ℕ) (a f p g x : ℕ → ℝ) (k z : ℝ)
    (hp : ∀ i ≤ n, 0 < p i) (pa : p 0 = a 0) (gf : g 0 = f 0)
    (pp : ∀ i < n, p (i+1) = a (i+1) - k*k / p i)
    (gg : ∀ i < n, g (i+1) = f (i+1) - k*g i / p i) :
    2*z*(∑ i ∈ Finset.range (n+1), f i*x i) ≤
    (∑ i ∈ Finset.range (n+1), a i*(x i)^2) +
    (∑ i ∈ Finset.range n, 2*k*x i*x (i+1)) +
    z^2*(∑ i ∈ Finset.range (n+1), (g i)^2/p i) := by
  have h := sweepBound n a f p g x k z hp pa gf pp gg
  have ht : 0 ≤ p n*(x n)^2-2*z*g n*x n + z^2*((g n)^2/p n) := by
    have he := sweepStep (hp n le_rfl) (x n) 0 k 0 (g n) z
    have hn := mul_nonneg (hp n le_rfl).le (sq_nonneg (x n + (k*0-z*g n)/p n))
    linarith only [he, hn]
  simp only [mul_assoc (2*z), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum] at h
  rw [Finset.sum_range_succ (fun i => (g i)^2/p i)]
  linarith only [ht, h]

theorem dualPrice {p : ℝ} (hp : 0 < p) (cost v : ℝ)
    (h : ∀ z : ℝ, 2*z*v ≤ cost + z^2*p) : v^2/p ≤ cost := by
  specialize h (v/p)
  field_simp at h ⊢
  linarith

#print axioms sweepStep
#print axioms sweepBound
#print axioms priceBound
#print axioms dualPrice

end Filter88.Dual88
end
