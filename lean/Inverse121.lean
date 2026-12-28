import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

namespace Filter121.Inverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- For two residual vectors the difference is x, the difference of roots R z.
-- The row p acts on preimages. The signed projected term is p x.
theorem right (R : E →L[ℝ] E) (L : E →L[ℝ] ℝ) (x z : E) (q : ℝ)
    (hq : 0 ≤ q) (h : q < 1) (hd : ‖z-x‖ ≤ q * ‖z‖) :
    ‖z‖ ≤ ‖x‖ / (1-q) ∧ ‖R z‖ ≤ ‖R‖ * (‖x‖ / (1-q)) ∧
    ‖L (R z) - L (R x)‖ ≤ ‖L.comp R‖ * (q * (‖x‖ / (1-q))) := by
  have hz : ‖z‖ ≤ ‖x‖ / (1-q) := by
    rw [le_div_iff₀ (sub_pos.mpr h)]
    linarith [norm_sub_norm_le z x]
  refine ⟨hz, (R.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)), ?_⟩
  rw [← map_sub, ← map_sub]
  exact ((L.comp R).le_opNorm (z-x)).trans (mul_le_mul_of_nonneg_left
    (hd.trans (mul_le_mul_of_nonneg_left hz hq)) (norm_nonneg _))

theorem inject (R A : E →L[ℝ] E) (q : ℝ) (h : q < 1)
    (hd : ∀ z, ‖z-A (R z)‖ ≤ q * ‖z‖) : Function.Injective R := by
  intro x y he
  have e := hd (x-y)
  rw [map_sub, he, sub_self, map_zero, sub_zero] at e
  by_contra hxy
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  linarith [mul_lt_mul_of_pos_right h hp]
#print axioms right
#print axioms inject
end Filter121.Inverse
