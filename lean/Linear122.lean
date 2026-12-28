import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

namespace Filter122.Linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- Work in the order A B, including for an averaged Jacobian.
theorem solve (A B : E →L[ℝ] E) (q : ℝ) (hq : 0 ≤ q) (h : q < 1)
    (hd : ∀ z, ‖A (B z) - z‖ ≤ q * ‖z‖) (r : E) :
    ∃ z, A (B z) = r ∧ ‖z‖ ≤ ‖r‖ / (1-q) ∧
      (∀ x, A x = r → x = B z) ∧
      ∀ L : E →L[ℝ] ℝ, ‖L (B z) - L (B r)‖ ≤
        ‖L.comp B‖ * (q * (‖r‖ / (1-q))) := by
  have hi : Function.Injective (A.comp B).toLinearMap := by
    intro x y he
    change A (B x) = A (B y) at he
    have e := hd (x-y)
    rw [map_sub, map_sub, he, sub_self, zero_sub, norm_neg] at e
    by_contra hxy
    linarith [mul_lt_mul_of_pos_right h (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]
  have hs := LinearMap.injective_iff_surjective.mp hi
  have hA : Function.Injective A.toLinearMap := by
    apply LinearMap.injective_iff_surjective.mpr
    intro y
    obtain ⟨z,hz⟩ := hs y
    exact ⟨B z, hz⟩
  obtain ⟨z,hz⟩ := hs r
  change A (B z) = r at hz
  have e := hd z
  rw [hz, norm_sub_rev] at e
  have hb : ‖z‖ ≤ ‖r‖ / (1-q) := by
    rw [le_div_iff₀ (sub_pos.mpr h)]
    linarith [norm_sub_norm_le z r]
  refine ⟨z,hz,hb,fun x hx => hA (hx.trans hz.symm), ?_⟩
  intro L
  rw [← map_sub, ← map_sub]
  exact ((L.comp B).le_opNorm (z-r)).trans (mul_le_mul_of_nonneg_left
      (e.trans (mul_le_mul_of_nonneg_left hb hq)) (norm_nonneg _))

#print axioms solve
end Filter122.Linear
