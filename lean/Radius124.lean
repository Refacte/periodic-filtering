import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Filter124.Radius
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem gap (L : E →ₗ[ℝ] F) (c : F) (u v : E) (p : ℝ)
    (h : ∀ d, ⟪L d,L v+c⟫ = p*⟪d,v⟫) :
    ‖L u+c‖^2 = ‖L v+c‖^2 + p*(‖u‖^2 - ‖v‖^2)
      - (p*‖u-v‖^2-‖L (u-v)‖^2) := by
  have he := h (u-v)
  rw [map_sub, inner_sub_left,inner_sub_left,inner_add_right,inner_add_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  rw [map_sub, norm_add_sq_real, norm_add_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  linarith

theorem sharp (L : E →ₗ[ℝ] F) (c : F) (v : E) (p B : ℝ)
    (hp : 0 < p) (hu : ∀ d : E, ‖L d‖^2 ≤ p*‖d‖^2)
    (h : ∀ d, ⟪L d,L v+c⟫ = p*⟪d,v⟫) :
    (∀ u, ‖u‖^2 < B → ‖L u+c‖^2 < ‖L v+c‖^2) ↔ B ≤ ‖v‖^2 := by
  constructor
  · exact fun hb => le_of_not_gt fun hlt => (lt_irrefl _) (hb v hlt)
  · intro hb u hlt
    rw [gap L c u v p h]
    linarith [hu (u-v),mul_lt_mul_of_pos_left (hlt.trans_le hb) hp]

theorem truncation (r s p : ℝ) (hr : 289 ≤ r) (hs : r ≤ s)
    (hp : 0.004 < p) (h : p*(s^2-r^2) ≤ 8/10^11) :
    s-r < 4/10^11 := by
  have ht : 0.004*(s^2-r^2) ≤ 8/10^11 :=
    (mul_le_mul_of_nonneg_right hp.le (by nlinarith)).trans h
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s+r-578 by linarith)]

#print axioms gap
#print axioms sharp
#print axioms truncation
end Filter124.Radius
