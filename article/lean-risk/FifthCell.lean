import PhaseCell

namespace Periodic.FifthCell
noncomputable section
set_option maxHeartbeats 1200000

/-- Bounds for the derivative of the compensated angle at zero. -/
theorem derivative {x : ℝ} (p : 0 < x) (q : x < 1/3) :
    let D := (1-x)⁻¹^2-1
    2*x ≤ D ∧ D ≤ 4*x ∧ D - 2*x ≤ 7*x^2 := by
  have b : 0 < 1-x := by linarith
  have u : 0 < (1-x)^2 := by positivity
  have l : 0 ≤ x^2*(3-2*x) := by
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have t : 0 ≤ x*(2-7*x+4*x^2) := by
    apply mul_nonneg p.le
    nlinarith [sq_nonneg (x-1/3)]
  have v : 0 ≤ x^2*(4-12*x+7*x^2) := by
    apply mul_nonneg (sq_nonneg _)
    nlinarith
  dsimp
  rw [inv_pow,← one_div]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ u]
    linarith
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ u]
    linarith
  · rw [sub_le_iff_le_add, sub_le_iff_le_add, div_le_iff₀ u]
    linarith

theorem deviation {x r : ℝ} (p : 0 < x) (q : x < 1/3)
    (a : 1/3 ≤ r) (b : r ≤ 1/3+2*x) :
    |((1-x)⁻¹^2-1)*(2/(3*(1-x))-r) - (2/3)*x| ≤ 11*x^2 := by
  let D := (1-x)⁻¹^2-1
  let A := 2/(3*(1-x))-r
  obtain ⟨l,u,v⟩ := derivative p q
  have den : 0 < 3*(1-x) := by linarith
  have alo : 1/3-2*x ≤ A := by
    unfold A
    rw [le_sub_iff_add_le, le_div_iff₀ den]
    nlinarith [mul_le_mul_of_nonneg_right b den.le]
  have ahi : A ≤ 1/3+2*x := by
    unfold A
    rw [sub_le_iff_le_add, div_le_iff₀ den]
    nlinarith [mul_le_mul_of_nonneg_right a den.le]
  have nn : 0 ≤ D := by unfold D; linarith
  change |D*A-(2/3)*x| ≤ 11*x^2
  have z : D*x ≤ 4*x^2 := by
    unfold D
    nlinarith [mul_le_mul_of_nonneg_right u p.le]
  change 2*x ≤ D at l
  change D-2*x ≤ 7*x^2 at v
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left alo nn]
  · nlinarith [mul_le_mul_of_nonneg_left ahi nn]

#print axioms derivative
#print axioms deviation
end
end Periodic.FifthCell
