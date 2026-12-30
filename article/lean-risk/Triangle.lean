import Hat
open MeasureTheory Set
namespace Periodic.Triangle
noncomputable section
set_option maxHeartbeats 1200000

def kernel (p : ℝ → ℝ) (j x : ℝ) : ℝ := max (1 - |x-j|) 0 * p x

theorem support (p : ℝ → ℝ) (j : ℝ) (hj : 0 ≤ j) :
    (∫ x in Ioi (0:ℝ), kernel p j x) =
    ∫ x in (max 0 (j-1))..(j+1), kernel p j x := by
  rw [intervalIntegral.integral_of_le (by exact max_le (by linarith) (by linarith)),
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc (max 0 (j-1)) (j+1)
  · have ht : x ∈ Ioi (0:ℝ) := lt_of_le_of_lt (le_max_left _ _) hx.1
    rw [indicator_of_mem hx, indicator_of_mem ht]
  · rw [indicator_of_notMem hx]
    by_cases ht : x ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem ht]
      have hu : 1 ≤ |x-j| := by
        by_contra! hh
        have h := abs_lt.mp hh
        exact hx ⟨max_lt ht (by linarith [h.1]), by linarith [h.2]⟩
      rw [kernel,max_eq_right (by linarith : 1 - |x-j| ≤ 0),zero_mul]
    · rw [indicator_of_notMem ht]

theorem left (p : ℝ → ℝ) (j : ℝ) :
    (∫ x in (j-1)..j, kernel p j x) =
    ∫ t in (0:ℝ)..1, t*p (j-1+t) := by
  have h := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := 1) (kernel p j) (j-1)
  rw [add_zero,sub_add_cancel] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only [kernel]
  rw [abs_of_nonpos (show j-1+t-j ≤ 0 by linarith [ht.2]), show 1 - -(j-1+t-j) = t by ring,
      max_eq_left ht.1]

theorem right (p : ℝ → ℝ) (j : ℝ) :
    (∫ x in j..(j+1), kernel p j x) =
    ∫ t in (0:ℝ)..1, (1-t)*p (j+t) := by
  have h := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := 1) (kernel p j) j
  rw [add_zero] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only [kernel]
  rw [add_sub_cancel_left,abs_of_nonneg ht.1,max_eq_left (sub_nonneg.mpr ht.2)]

/-- Conversion from the usual triangular weight on the half-line. -/
theorem ordinary (p : ℝ → ℝ) (hp : Continuous p) (j : ℕ) :
    (∫ x in Ioi (0:ℝ), max (1 - |x-(j:ℝ)|) 0 * p x) = Hat.hat p j := by
  have hc : Continuous (kernel p j) := by unfold kernel;fun_prop
  change (∫ x in Ioi (0:ℝ), kernel p j x) = _
  rw [support p j (Nat.cast_nonneg _),Hat.hat]
  by_cases h : j = 0
  · subst j
    rw [if_pos rfl,Nat.cast_zero,max_eq_left (by norm_num : (0:ℝ)-1 ≤ 0),right]
    simp only [zero_add]
  · have h1 : (1:ℝ) ≤ j := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    rw [if_neg h,max_eq_right (sub_nonneg.mpr h1),
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (j:ℝ))
        (hc.intervalIntegrable _ _),
      left,right,Taper.mass]
    exact (intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm

#print axioms support
#print axioms left
#print axioms right
#print axioms ordinary
end
end Periodic.Triangle
