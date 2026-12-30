import LogStrip
namespace Periodic.LogChain
noncomputable section
open LogStrip
set_option maxHeartbeats 1800000

/-- A comparison at the true terminal. The two terminal displacements have
opposing variational signs. The two logarithmic estimates hold even if
increasing the incoming parameter decreases the outgoing response. -/
structure Pair (x y u w M : ℝ) : Prop where
  inputs : ∃ z z' v : ℝ, 0 < v ∧ v ≤ M ∧
    0 ≤ (v-w)*(z-z') ∧ (u-w)*(z-z') ≤ 0 ∧ (z=z' → v=w) ∧
    gap u v ≤ 3/5 ∧ gap u v ≤ 3/5 * gap x y

theorem one {x y u w M : ℝ} (hu : 0 < u ∧ u ≤ M) (h : Pair x y u w M) :
    (0 < w ∧ w ≤ M) ∧ gap u w ≤ 3/5 ∧ gap u w ≤ 3/5 * gap x y := by
  obtain ⟨z,z',v,p,q,a,b,c,d,e⟩ := h.inputs
  obtain ⟨k,l⟩ := transfer hu.1 p hu.2 q (join a b c)
  exact ⟨k,l.trans d,l.trans e⟩

theorem chain (q x y : ℕ → ℝ) (hx : ∀ j, 0 < x j ∧ x j ≤ 3*q j)
    (h0 : 0 < y 0 ∧ y 0 ≤ 3*q 0)
    (links : ∀ j, 0 < y j ∧ y j ≤ 3*q j →
       Pair (x j) (y j) (x (j+1)) (y (j+1)) (3*q (j+1))) (n : ℕ) :
    (0 < y n ∧ y n ≤ 3*q n) ∧
       (0 < n → gap (x n) (y n) ≤ (3/5)^n) := by
  induction n with
  | zero => exact ⟨h0,by omega⟩
  | succ n ih =>
    obtain ⟨a,b,c⟩ := one (hx (n+1)) (links n ih.1)
    refine ⟨a,fun _ => ?_⟩
    by_cases k : n=0
    · subst n
      simpa using b
    · rw [pow_succ,mul_comm]
      exact c.trans (mul_le_mul_of_nonneg_left (ih.2 (by omega)) (by norm_num))

theorem geometric (q x y : ℕ → ℝ) (hx : ∀ j, 0 < x j ∧ x j ≤ 3*q j)
    (h0 : 0 < y 0 ∧ y 0 ≤ 3*q 0)
    (links : ∀ j, 0 < y j ∧ y j ≤ 3*q j →
       Pair (x j) (y j) (x (j+1)) (y (j+1)) (3*q (j+1))) {r : ℕ} (hr : 0 < r) :
    |x r-y r| ≤ 3*q r*(3/5)^r := by
  obtain ⟨b,d⟩ := chain q x y hx h0 links r
  exact (absolute (hx r).1 b.1 (hx r).2 b.2).trans
    (mul_le_mul_of_nonneg_left (d hr) (b.1.le.trans b.2))

#print axioms one
#print axioms chain
#print axioms geometric
end
end Periodic.LogChain
