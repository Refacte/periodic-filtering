import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Filter116.Recovery
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem orthogonal_cost (p z : E) (h : ⟪p,z⟫ = 0) :
    ‖p+z‖^2 = ‖p‖^2 + ‖z‖^2 := by
  rw [norm_add_sq_real, h]
  ring

theorem radius (p z : E) (B : ℝ) (h : ⟪p,z⟫ = 0) (hb : ‖p+z‖ ≤ B) :
    ‖z‖ ≤ Real.sqrt (B^2 - ‖p‖^2) := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [orthogonal_cost p z h] at h1
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem projected_coordinate (p z e v : E) (B : ℝ)
    (h : ⟪p,z⟫ = 0) (hb : ‖p+z‖ ≤ B) (he : ⟪e-v,z⟫ = 0) :
    |⟪e,p+z⟫ - ⟪e,p⟫| ≤ ‖v‖ * Real.sqrt (B^2 - ‖p‖^2) := by
  rw [inner_sub_left, sub_eq_zero] at he
  rw [inner_add_right, add_sub_cancel_left, he, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm v z).trans
    (mul_le_mul_of_nonneg_left (radius p z B h hb) (norm_nonneg _))

-- Every point of the interval is attained by a correction in the null direction.
theorem attainable (p e v : E) (B t : ℝ) (hb : ‖p‖ ≤ B)
    (hp : ⟪p,v⟫ = 0) (he : ⟪e-v,v⟫ = 0)
    (ht : |t| ≤ ‖v‖ * Real.sqrt (B^2 - ‖p‖^2)) :
    ∃ c : ℝ, ‖p+c • v‖ ≤ B ∧ ⟪e,p+c • v⟫ = ⟪e,p⟫ + t := by
  by_cases hv : v = 0
  · have eq : t = 0 := abs_nonpos_iff.mp (by simpa [hv] using ht)
    exact ⟨0, by simpa using hb, by simp [eq]⟩
  have hn := norm_pos_iff.mpr hv
  let c := t / ‖v‖^2
  have hc : ‖c • v‖ ≤ Real.sqrt (B^2 - ‖p‖^2) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ = |t| / ‖v‖ := by
        dsimp [c]
        rw [abs_div,abs_of_pos (by positivity : 0 < ‖v‖^2)]
        field_simp
      _ ≤ _ := (div_le_iff₀ hn).mpr (by rwa [mul_comm] at ht)
  refine ⟨c,?_,?_⟩
  · have hc2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    rw [Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hb 2))] at hc2
    apply le_of_sq_le_sq _ ((norm_nonneg _).trans hb)
    rw [orthogonal_cost p _ (by rw [real_inner_smul_right, hp, mul_zero])]
    linarith
  · rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq] at he
    rw [inner_add_right,real_inner_smul_right, he, show c * ‖v‖^2 = t from
      div_mul_cancel₀ t (by positivity)]

theorem null_direction (w e : E) (hw : w ≠ 0) :
    ⟪w,e - (⟪w,e⟫ / ‖w‖^2) • w⟫ = 0 := by
  have h := norm_pos_iff.mpr hw
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (by positivity), sub_self]

theorem projection_cost (w e : E) (hw : w ≠ 0) (he : ‖e‖ = 1) :
    ‖e - (⟪w,e⟫ / ‖w‖^2) • w‖^2 = 1 - ⟪w,e⟫^2 / ‖w‖^2 := by
  have h := norm_pos_iff.mpr hw
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm w e, he, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

#print axioms orthogonal_cost
#print axioms radius
#print axioms projected_coordinate
#print axioms attainable
#print axioms null_direction
#print axioms projection_cost
end Filter116.Recovery
