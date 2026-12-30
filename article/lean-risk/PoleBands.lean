import PoleMom

namespace Periodic.PoleBands
noncomputable section
open PoleMom
set_option maxHeartbeats 2200000
variable {ι : Type*} [Fintype ι] {c r : ι → ℝ} {n : ℕ}
variable (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 ≤ r i) (hm : ∀ a, 0 < m c r a)
include hc hr hm

theorem chain (a : ℕ → ℕ) (ha : ∀ j < n, a j < a (j+1))
    (h : ∀ j < n, R c r (a (j+1)) ≤ (1/16) * R c r (a j + 1))
    (i k : ℕ) (hik : i < k) (hk : k ≤ n) :
    a i < a k ∧ R c r (a k) ≤ (1/16:ℝ)^(k-i) * R c r (a i + 1) := by
  change i+1 ≤ k at hik
  induction k,hik using Nat.le_induction with
  | base =>
    rw [show i+1-i=1 by omega,pow_one]
    exact ⟨ha i hk,h i hk⟩
  | succ k hik ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    refine ⟨h₁.trans (ha k hk),?_⟩
    have hu := anti hc hr (a k) (a k + 1) (by omega) (by omega) hm
    rw [show k+1-i=k-i+1 by omega,pow_succ',mul_assoc]
    exact (h k hk).trans (mul_le_mul_of_nonneg_left (hu.trans h₂) (by norm_num))

theorem jumps (a : ℕ → ℕ) (ha : ∀ j < n, a j < a (j+1))
    (h : ∀ j < n, R c r (a (j+1)) ≤ (1/16) * R c r (a j + 1)) :
    n+1 ≤ Fintype.card ι := by
  let V : Matrix (Fin (n+1)) ι ℝ := fun i k => vec c r (a i.val) k
  apply PoleGram.rank V
  · intro i
    rw [Matrix.mul_apply]
    exact unit hc hr hm _
  · intro i j hij
    obtain ⟨hle,hgap⟩ := chain hc hr hm a ha h i j hij (by omega)
    rw [Matrix.mul_apply]
    exact cross hc hr hm _ _ _ hle hgap

/-- Isolation and a local ratio drop at each listed depression bound the
length of any finite increasing list of such sites. -/
theorem count (i : ℕ → ℕ) (h₀ : ∀ j < n, 2 ≤ i j)
    (hi : ∀ j, j+1 < n → i j + 2 ≤ i (j+1))
    (hg : ∀ j < n, 16 * R c r (i j + 1) ≤ R c r (max 1 (i j - 2))) :
    n ≤ 2 * (Fintype.card ι - 1) := by
  let a : ℕ → ℕ := fun k => if k = 0 then 0 else i (2*(k-1)) + 1
  have step (k : ℕ) (hk : k < (n+1)/2) :
      a (k+1) = i (2*k) + 1 ∧ a k + 1 ≤ max 1 (i (2*k) - 2) := by
    refine ⟨by simp [a],?_⟩
    by_cases h : k = 0
    · simp [a,h]
    · have u := hi (2*(k-1)) (by omega)
      have v := hi (2*(k-1)+1) (by omega)
      rw [show 2*(k-1)+1+1=2*k by omega] at v
      simp only [a,if_neg h]
      omega
  have q : (n+1)/2+1 ≤ Fintype.card ι := by
    apply jumps hc hr hm a
    · intro k hk
      obtain ⟨u,v⟩ := step k hk
      have w := h₀ (2*k) (by omega)
      omega
    · intro k hk
      obtain ⟨u,v⟩ := step k hk
      rw [u]
      have hl := anti hc hr _ _ (Nat.succ_pos _) v hm
      linarith only [hl,hg (2*k) (by omega)]
  omega

#print axioms chain
#print axioms jumps
#print axioms count
end
end Periodic.PoleBands
