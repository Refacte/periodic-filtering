import MatchedGrowth
namespace Periodic.MatchedAtan
noncomputable section
open Real Set Periodic.MatchedGrowth
set_option maxHeartbeats 1500000
variable {u v z : ℝ}

theorem derivative (u : ℝ) :
    HasDerivAt (fun t => t-arctan t) (u^2/(1+u^2)) u := by
  convert (hasDerivAt_id' u).sub (hasDerivAt_arctan u) using 1
  field_simp
  ring

theorem cubic (hu : 0 ≤ u) : 0 ≤ u - arctan u ∧ u - arctan u ≤ u^3/3 := by
  have h := growth (c := 1) (n := 2) (f := fun z => z-arctan z) hu (by
    intro z _
    refine ⟨_,derivative z,by positivity,?_⟩
    rw [one_mul]
    exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
  norm_num at h ⊢
  exact h

theorem scaled (hv : 0 < v) (hz : 0 < z) :
    0 ≤ 2/z - 2/√v * arctan (√v/z) ∧
    2/z - 2/√v * arctan (√v/z) ≤ 2*v/3*(1/z)^3 := by
  obtain ⟨a,b⟩ := cubic (by positivity : 0 ≤ √v/z)
  have h : 2/z - 2/√v * arctan (√v/z) = 2/√v*(√v/z-arctan (√v/z)) := by
    field_simp
  rw [h]
  refine ⟨mul_nonneg (by positivity) a,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2/√v))
  field_simp
  rw [sq_sqrt hv.le]

def A (v z : ℝ) := 2/√v * (arctan (√v) + arctan (√v/z))

theorem angular (hv : 0 < v) (hz : 4/5 ≤ z) :
    0 ≤ 2+2/z-A v z ∧ 2+2/z-A v z ≤ 2*v := by
  have hp : 0 < z := by linarith
  obtain ⟨a,b⟩ := scaled hv hp
  obtain ⟨c,d⟩ := scaled hv zero_lt_one
  norm_num at c d
  have he : (1/z)^3 ≤ (5/4)^3 :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).mpr (by linarith)) 3
  have hf := mul_le_mul_of_nonneg_left he hv.le
  unfold A
  constructor <;> linarith

#print axioms derivative
#print axioms cubic
#print axioms scaled
#print axioms angular
end
end Periodic.MatchedAtan
