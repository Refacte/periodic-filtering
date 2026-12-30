import EscapeMajor
namespace Periodic.EscapeTail
noncomputable section
open Polynomial Finset Periodic.EscapeMajor
set_option maxHeartbeats 1000000
variable {x v t ρ : ℝ} {j m : ℕ}

/-- Absolute coefficient comparison is valid even for a negative initial coordinate. -/
theorem majorant (hv : 0 ≤ v) (x : ℝ) (j i : ℕ) :
    |(orbit v x j).coeff i| ≤ (orbit v |x| j).coeff i := by
  induction j generalizing i with
  | zero =>
    rw [orbit, orbit, coeff_C, coeff_C]
    split <;> simp
  | succ j ih =>
    cases i with
    | zero => rw [zero, zero]
    | succ i =>
      rw [coefficient, coefficient]
      apply (abs_add_le _ _).trans
      apply add_le_add (ih _)
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply (abs_add_le _ _).trans
      apply add_le_add
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro r _
        rw [abs_mul]
        exact mul_le_mul (ih r) (ih (i-r)) (abs_nonneg _) ((abs_nonneg _).trans (ih r))
      · split
        · exact (abs_of_nonneg hv).le
        · simp

theorem budget (hρ : 0 ≤ ρ) (h : 4*t*ρ*j ≤ 1) :
    ρ+j*(5*t*ρ^2/2) ≤ 2*ρ := by
  linarith [mul_le_mul_of_nonneg_right h hρ]

theorem cumulative (hv : 0 ≤ v) (hv' : v ≤ ρ^2) (hx : |x| ≤ ρ)
    (ht : 0 ≤ t) (h : 4*t*ρ*j ≤ 1) :
    0 ≤ (orbit v |x| j).eval t ∧ (orbit v |x| j).eval t ≤ ρ+j*(5*t*ρ^2/2) := by
  have hρ := (abs_nonneg x).trans hx
  induction j with
  | zero => simpa [orbit] using And.intro (abs_nonneg x) hx
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have hn : 4*t*ρ*n ≤ 1 := by linarith [show 0 ≤ 4*t*ρ by positivity]
    obtain ⟨a,b⟩ := ih hn
    have hc := pow_le_pow_left₀ a (b.trans (budget hρ hn)) 2
    rw [eval_step, Nat.cast_succ]
    constructor
    · positivity
    · linarith only [b, mul_le_mul_of_nonneg_left (add_le_add hc hv') ht]

theorem barrier (hv : 0 ≤ v) (hv' : v ≤ ρ^2) (hx : |x| ≤ ρ)
    (ht : 0 ≤ t) (h : 4*t*ρ*j ≤ 1) :
    (orbit v |x| j).eval t ≤ 2*ρ :=
  (cumulative hv hv' hx ht h).2.trans (budget ((abs_nonneg x).trans hx) h)

/-- Weighted tail control for arbitrary finite polynomials. -/
theorem weighted (p q : Polynomial ℝ) (h : ∀ i, |p.coeff i| ≤ q.coeff i)
    (ht : 1 ≤ t) (m : ℕ) :
    |p.eval 1 - cut p m| * t^(m+1) ≤ q.eval t := by
  let n := p.natDegree + q.natDegree + m + 1
  have hp : p.natDegree < n := by unfold n; omega
  have hq : q.natDegree < n := by unfold n; omega
  have hm : m+1 ≤ n := by unfold n; omega
  have ht' : 0 ≤ t := by linarith
  rw [eval_eq_sum_range' hp, eval_eq_sum_range' hq]
  simp only [one_pow, mul_one, cut]
  rw [← Finset.sum_range_add_sum_Ico _ hm, add_sub_cancel_left]
  apply le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity))
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ Finset.Ico (m+1) n, q.coeff i * t^i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (h i) (pow_le_pow_right₀ ht (Finset.mem_Ico.mp hi).1)
        (by positivity) ((abs_nonneg _).trans (h i))
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      · intro i _ _
        exact mul_nonneg ((abs_nonneg _).trans (h i)) (by positivity)

theorem tail (hv : 0 ≤ v) (hv' : v ≤ ρ^2) (hx : |x| ≤ ρ) (ht : 1 ≤ t)
    (h : 4*t*ρ*j ≤ 1) (m : ℕ) :
    |(orbit v x j).eval 1 - cut (orbit v x j) m| ≤ 2*ρ / t^(m+1) := by
  have hpos : 0 < t := by linarith
  rw [le_div_iff₀ (by positivity : 0 < t^(m+1))]
  exact (weighted _ _ (majorant hv x j) ht m).trans (barrier hv hv' hx hpos.le h)

#print axioms majorant
#print axioms budget
#print axioms cumulative
#print axioms barrier
#print axioms weighted
#print axioms tail
end
end Periodic.EscapeTail
