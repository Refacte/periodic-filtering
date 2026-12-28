import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

namespace Filter120.Blocks
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem bound (T P : E →L[ℝ] E) (z x y : E) (a b c : ℝ)
    (hz : ‖z‖ ≤ a) (hx : ‖x-P z‖ ≤ b) (hy : ‖y-T x‖ ≤ c) :
    ‖y-(T.comp P) z‖ ≤ ‖T‖*b+c ∧ ‖y‖ ≤ ‖T.comp P‖*a+(‖T‖*b+c) := by
  have aux : ‖y-(T.comp P) z‖ ≤ ‖T‖*b+c := by
    calc
      _ = ‖y-T x+T (x-P z)‖ := by rw [map_sub,ContinuousLinearMap.comp_apply,sub_add_sub_cancel]
      _ ≤ ‖y-T x‖+‖T (x-P z)‖ := norm_add_le _ _
      _ ≤ ‖T‖*b+c := by
        have h := (T.le_opNorm (x-P z)).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg T))
        linarith
  have h := ((T.comp P).le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  exact ⟨aux, by linarith [norm_sub_norm_le y ((T.comp P) z)]⟩

#print axioms bound
end Filter120.Blocks
