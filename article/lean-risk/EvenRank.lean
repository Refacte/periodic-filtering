import PoleBands

namespace Periodic.EvenRank
noncomputable section
open PoleMom
set_option maxHeartbeats 2200000
variable {ι : Type*} [Fintype ι] {c r : ι → ℝ} {n : ℕ}
variable (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 ≤ r i) (hm : ∀ a, 0 < m c r a)
include hc hr hm


theorem separated (i : ℕ → ℕ) (h₀ : ∀ j < n, 2 ≤ i j)
    (hi : ∀ j, j+1 < n → i j + 4 ≤ i (j+1))
    (hg : ∀ j < n, 16 * R c r (i j + 1) ≤ R c r (max 1 (i j - 2))) :
    n+1 ≤ Fintype.card ι := by
  let a : ℕ → ℕ := fun k => if k = 0 then 0 else i (k-1) + 1
  have step (k : ℕ) (hk : k < n) :
      a (k+1) = i k + 1 ∧ a k + 1 ≤ max 1 (i k - 2) := by
    refine ⟨by simp [a],?_⟩
    cases k with
    | zero => simp [a]
    | succ k =>
      have h := hi k hk
      simp [a]
      omega
  apply PoleBands.jumps hc hr hm a
  · intro k hk
    obtain ⟨u,v⟩ := step k hk
    have w := h₀ k hk
    omega
  · intro k hk
    obtain ⟨u,v⟩ := step k hk
    rw [u]
    have hl := anti hc hr _ _ (Nat.succ_pos _) v hm
    linarith only [hl,hg k hk]

omit hc hr hm in
theorem split {i j : ℕ} (h : Even i) (a : j ≤ i+1) (b : i ≤ j+2) :
    (Even j ∧ (i = j ∨ i = j+2)) ∨ (¬ Even j ∧ (i+1 = j ∨ i = j+1)) := by
  simp only [Nat.even_iff] at *
  omega

omit hc hr hm in
theorem count {f : ℕ → ℕ} (u : ℕ) (h : ∀ k, f k + 8 ≤ 4*(f (k+1)+8))
    (last : f u = 8) : f 0 + 8 ≤ 16*4^u := by
  have a (m : ℕ) : f 0 + 8 ≤ 4^m*(f m + 8) := by
    induction m with
    | zero => simp
    | succ m ih =>
      apply le_trans ih
      rw [pow_succ,mul_assoc]
      exact Nat.mul_le_mul_left _ (h m)
  have b := a u
  rw [last] at b
  rw [mul_comm]
  exact b

#print axioms separated
#print axioms split
#print axioms count
end
end Periodic.EvenRank
