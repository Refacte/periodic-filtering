import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Filter123.Project
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem residual (x : E) (q : F) (a u v w : E) (b s t r : F)
    (l j k : ℝ) :
    (⟪a,x⟫+⟪b,q⟫) - (l*(⟪u,x⟫+⟪s,q⟫)+j*(⟪v,x⟫+⟪t,q⟫)+k*(⟪w,x⟫+⟪r,q⟫)) =
    ⟪a-(l • u+j • v+k • w),x⟫+⟪b-(l • s+j • t+k • r),q⟫ := by
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left]
  ring

theorem estimate (x a : E) (q b : F) (d c h L J : ℝ)
    (hx : ‖x‖ ≤ L) (hq : ‖q‖ ≤ J) (hc : |c| ≤ h)
    (he : d-c = ⟪a,x⟫ + ⟪b,q⟫) :
    |d| ≤ h + ‖a‖*L + ‖b‖*J := by
  have hu : |⟪a,x⟫| ≤ ‖a‖*L := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm a x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hv : |⟪b,q⟫| ≤ ‖b‖*J := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm b q).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  rw [show d = c + (⟪a,x⟫ + ⟪b,q⟫) by linarith, add_assoc h]
  exact (abs_add_le _ _).trans (add_le_add hc ((abs_add_le _ _).trans (add_le_add hu hv)))


theorem thresholds (t : ℕ → ℝ) (c : ℝ)
    (h : ∀ n, 26 ≤ n → n < 229 → t 229 < t n)
    (k : ∀ n, 230 < n → n ≤ 247 → t n < t 230) :
    ((∀ n, 26 ≤ n → n ≤ 229 → c-t n < 0) ∧
    (∀ n, 230 ≤ n → n ≤ 247 → 0 < c-t n)) ↔ t 230 < c ∧ c < t 229 := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨sub_pos.mp (h₂ 230 le_rfl (by decide)),
      sub_neg.mp (h₁ 229 (by decide) le_rfl)⟩
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro i l u
      rcases u.eq_or_lt with rfl|hu
      · exact sub_neg.mpr h₂
      exact sub_neg.mpr (h₂.trans (h i l hu))
    · intro i l u
      rcases l.eq_or_lt with rfl|hl
      · exact sub_pos.mpr h₁
      exact sub_pos.mpr ((k i hl u).trans h₁)

#print axioms residual
#print axioms estimate
#print axioms thresholds
end Filter123.Project
