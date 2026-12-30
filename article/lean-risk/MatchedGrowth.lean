import MatchedCell
namespace Periodic.MatchedGrowth
noncomputable section
open Real Set
set_option maxHeartbeats 1500000
variable {x c a b : ℝ} {f : ℝ → ℝ} {n : ℕ}

/-- Pointwise nonnegative derivatives suffice for the comparison, including
when endpoints are equal. -/
theorem rising (h : a ≤ b)
    (hd : ∀ z ∈ Icc a b, ∃ u, HasDerivAt f u z ∧ 0 ≤ u) :
    f a ≤ f b := by
  have hf : ∀ z ∈ Icc a b, DifferentiableAt ℝ f z := by
    intro z hz
    obtain ⟨_,hu,_⟩ := hd z hz
    exact hu.differentiableAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (show ContinuousOn f (Icc a b) from fun z hz => (hf z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hf z (interior_subset hz)).differentiableWithinAt) (by
      intro z hz
      obtain ⟨_,hu,hn⟩ := hd z (interior_subset hz)
      rwa [hu.deriv])
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem power_step (c : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (fun t : ℝ => c*t^(n+1)/(n+1)) (c*z^n) z := by
  have hd := (((hasDerivAt_id' z).pow (n+1)).const_mul c).div_const ((n:ℝ)+1)
  convert hd using 1
  push_cast
  field_simp

theorem growth (hx : 0 ≤ x)
    (hd : ∀ z ∈ Icc 0 x, ∃ u, HasDerivAt f u z ∧ 0 ≤ u ∧ u ≤ c*z^n) :
    0 ≤ f x - f 0 ∧ f x - f 0 ≤ c*x^(n+1)/(n+1) := by
  have h1 : f 0 ≤ f x := rising hx (by
    intro z hz
    obtain ⟨u,hu,hn,_⟩ := hd z hz
    exact ⟨u,hu,hn⟩)
  have h2 := rising (f := fun z => c*z^(n+1)/(n+1) - f z) hx (by
    intro z hz
    obtain ⟨u,hu,_,hh⟩ := hd z hz
    exact ⟨_,(power_step c n z).sub hu,sub_nonneg.mpr hh⟩)
  simp only [zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, zero_sub] at h2
  exact ⟨sub_nonneg.mpr h1,by linarith⟩

/-- Quadratic comparison, reflecting the argument to avoid a sign assumption
on the side of the orbit. -/
theorem quadratic (hx : -1 ≤ x)
    (hd : ∀ z : ℝ, -1 ≤ z → ∃ a, HasDerivAt f (z*a) z ∧ 0 ≤ a ∧ a ≤ c) :
    0 ≤ f x - f 0 ∧ f x - f 0 ≤ c*x^2/2 := by
  rcases le_total 0 x with h|h
  · have hi := growth (f := f) (n := 1) (c := c) h (by
      intro z hz
      obtain ⟨a,ha,hn,hu⟩ := hd z (by linarith [hz.1])
      exact ⟨_,ha,mul_nonneg hz.1 hn,by rw [pow_one,mul_comm]; exact mul_le_mul_of_nonneg_right hu hz.1⟩)
    simpa [one_add_one_eq_two] using hi
  · have hi := growth (f := fun z => f (-z)) (n := 1) (c := c) (neg_nonneg.mpr h) (by
      intro z hz
      obtain ⟨a,ha,hn,hu⟩ := hd (-z) (by linarith [hz.2])
      have ht : HasDerivAt (fun z => f (-z)) (a*z) z := by
        convert ha.comp z (hasDerivAt_id' z).neg using 1
        ring
      exact ⟨_,ht,mul_nonneg hn hz.1,by rw [pow_one]; exact mul_le_mul_of_nonneg_right hu hz.1⟩)
    simpa [one_add_one_eq_two] using hi

#print axioms rising
#print axioms power_step
#print axioms growth
#print axioms quadratic
end
end Periodic.MatchedGrowth
