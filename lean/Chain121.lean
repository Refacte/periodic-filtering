import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

namespace Filter121.Chain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Read the chain in the direction of propagation. No sign is dropped from P.
theorem signed (T P : ℕ → E →L[ℝ] E) (x : ℕ → E) (e b : ℕ → ℝ)
    (n : ℕ) (init : P 0 (x 0) = x 0) (zero : 0 ≤ b 0)
    (step : ∀ k < n, P (k+1) = (T k).comp (P k))
    (defect : ∀ k < n, ‖x (k+1) - T k (x k)‖ ≤ e k)
    (budget : ∀ k < n, ‖T k‖ * b k + e k ≤ b (k+1)) :
    ‖x n - P n (x 0)‖ ≤ b n ∧ ‖x n‖ ≤ ‖P n‖ * ‖x 0‖ + b n := by
  have main : ∀ i ≤ n, ‖x i - P i (x 0)‖ ≤ b i := by
    intro i
    induction i with
    | zero => intro _; simpa [init] using zero
    | succ i ih =>
      intro hi
      have hx := ih (Nat.le_of_succ_le hi)
      rw [step i hi, ContinuousLinearMap.comp_apply]
      calc
        _ = ‖x (i+1) - T i (x i) + T i (x i - P i (x 0))‖ := by
          rw [map_sub, sub_add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by
          have hb := ((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
          linarith [defect i hi, budget i hi])
  have h := main n le_rfl
  exact ⟨h, by linarith [norm_sub_norm_le (x n) (P n (x 0)), (P n).le_opNorm (x 0)]⟩

#print axioms signed
end Filter121.Chain
