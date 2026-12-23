import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter88.Seams88

/-- Section 108, the one constraint on the first block of innovations. -/
theorem telescope (w : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, z^(n-1-i) * (w (i+1)-z*w i)) =
      w n - z^n*w 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (∑ i ∈ Finset.range n, z^(n+1-1-i) * (w (i+1)-z*w i)) =
        z * ∑ i ∈ Finset.range n, z^(n-1-i) * (w (i+1)-z*w i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hil := Finset.mem_range.mp hi
      rw [show n+1-1-i = n-1-i+1 by omega, pow_succ]
      ring
    rw [Finset.sum_range_succ, hs, ih, show n+1-1-n = 0 by omega, pow_zero, pow_succ]
    ring

theorem blockConstraint (w : ℕ → ℝ) (μ d : ℝ) (K : ℕ) (h : w K = w 0+d) :
    (∑ i ∈ Finset.range K, (-μ)^(K-1-i) * (w (i+1)+μ*w i)) =
      (1-(-μ)^K)*w 0 + d := by
  have he := telescope w (-μ) K
  simp only [neg_mul, sub_neg_eq_add] at he
  rw [he, h]
  ring

theorem blockDrift (w : ℕ → ℝ) (d : ℝ) (K : ℕ) (h : ∀ i, w (i+K) = w i+d)
    (i n : ℕ) : w (i+n*K) = w i+n*d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h, ih, Nat.cast_succ]
    ring

theorem innovationDrift (w : ℕ → ℝ) (μ d : ℝ) (K : ℕ) (h : ∀ i, w (i+K) = w i+d)
    (i n : ℕ) :
    w (i+n*K+1)+μ*w (i+n*K) = w (i+1)+μ*w i+n*(1+μ)*d := by
  rw [show i+n*K+1 = (i+1)+n*K by omega, blockDrift w d K h, blockDrift w d K h]
  ring

/-- Weighted Cauchy lower bound after translating the linear condition. -/
theorem regression (p a b : ℕ → ℝ) (n : ℕ) (hp : ∀ i, 0 ≤ p i)
    (u : ℝ) :
    2*u*(∑ i ∈ Finset.range n, p i*a i*b i) -
      u^2*(∑ i ∈ Finset.range n, p i*(a i)^2) ≤
      ∑ i ∈ Finset.range n, p i*(b i)^2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith [mul_nonneg (hp i) (sq_nonneg (b i-u*a i))]

/-- Half of the symmetric stationary energy on an edge, with both end weights. -/
def cell (U ξ x y : ℝ) : ℝ := U/2*((1+ξ^2)*(x^2+y^2)+4*ξ*x*y)

theorem cellSquare (U ξ x y : ℝ) :
    cell U ξ x y = U*(1-ξ^2)/2*(x^2-y^2)+U*(y+ξ*x)^2 := by
  unfold cell
  ring

theorem outgoing (U ξ : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, cell U ξ (g i) (g (i+1))) =
      U*(1-ξ^2)/2*((g 0)^2-(g n)^2) +
      ∑ i ∈ Finset.range n, U*(g (i+1)+ξ*g i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, cellSquare]
    ring

theorem centerPrice {U : ℝ} (hU : 0 ≤ U) (ξ : ℝ)
    (g f : ℕ → ℝ) (n : ℕ) (h : g 0 = f 0) :
    U*(1-ξ^2)*((g 0)^2-((g n)^2+(f n)^2)/2) ≤
      (∑ i ∈ Finset.range n, cell U ξ (g i) (g (i+1))) +
      (∑ i ∈ Finset.range n, cell U ξ (f i) (f (i+1))) := by
  have pos : ∀ u : ℕ → ℝ, 0 ≤ ∑ i ∈ Finset.range n, U*(u (i+1)+ξ*u i)^2 :=
    fun _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [outgoing, outgoing, ← h]
  linarith [pos f, pos g]

#print axioms telescope
#print axioms blockConstraint
#print axioms blockDrift
#print axioms innovationDrift
#print axioms regression
#print axioms cellSquare
#print axioms outgoing
#print axioms centerPrice

end Filter88.Seams88
end
