import CriticalTriangle
namespace Periodic.CriticalPolynomial
open CriticalDegree CriticalTriangle
noncomputable section
set_option maxHeartbeats 1000000

/-- The triangular recurrence with n indexing p_n. The source
    coefficient is at power n+1 and the term at i=0 is zero. -/
def coeff (n : ℕ) : ℝ :=
  2/(n:ℝ) * (source n -
    ∑ i : Fin n, coeff i.val * (i.val.choose (n+1-i.val) : ℝ) * (1/2:ℝ)^(n+1-i.val))
termination_by n
decreasing_by exact i.isLt

theorem rows (m : ℕ) : Recurrence coeff m := by
  constructor
  · rw [coeff]
    simp
  · intro n _ _
    rw [coeff, ← Fin.sum_univ_eq_sum_range (fun i => term coeff n i) n]
    rfl

theorem continuous (p : ℕ → ℝ) (m : ℕ) : ContinuousAt (poly p m) 0 := by
  unfold poly
  fun_prop

#print axioms rows
#print axioms continuous
end
end Periodic.CriticalPolynomial

