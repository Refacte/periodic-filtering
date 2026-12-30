import LagWindow
import PoleBands
namespace Periodic.LagCount
noncomputable section
open PoleMom
set_option maxHeartbeats 1600000
variable {ι : Type*} [Fintype ι] {c r : ι → ℝ}
variable (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 ≤ r i)
    (hm : ∀ a, 0 < m c r a)
include hc hr hm

/-- A ratio screen alone gives linear cardinality, without isolation. -/
theorem bound {n : ℕ} (i : ℕ → ℕ) (h₀ : ∀ j < n, 2 ≤ i j)
    (hi : ∀ j k, j < k → k < n → i j + (k-j) ≤ i k)
    (hg : ∀ j < n, 16 * R c r (i j + 1) ≤ R c r (max 1 (i j - 2))) :
    n ≤ 4 * (Fintype.card ι - 1) := by
  let a : ℕ → ℕ := fun k => if k = 0 then 0 else i (4*(k-1)) + 1
  have step (k : ℕ) (hk : k < (n+3)/4) :
      a (k+1) = i (4*k) + 1 ∧ a k + 1 ≤ max 1 (i (4*k) - 2) := by
    refine ⟨by simp [a],?_⟩
    by_cases h : k = 0
    · simp [a,h]
    · have u := hi (4*(k-1)) (4*k) (by omega) (by omega)
      simp only [a,if_neg h]
      omega
  have q : (n+3)/4+1 ≤ Fintype.card ι := by
    apply PoleBands.jumps hc hr hm a
    · intro k hk
      obtain ⟨u,v⟩ := step k hk
      have w := h₀ (4*k) (by omega)
      omega
    · intro k hk
      obtain ⟨u,v⟩ := step k hk
      rw [u]
      have hl := anti hc hr _ _ (Nat.succ_pos _) v hm
      linarith only [hl,hg (4*k) (by omega)]
  omega

#print axioms bound
end
end Periodic.LagCount
