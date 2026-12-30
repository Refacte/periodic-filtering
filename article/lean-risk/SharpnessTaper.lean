import Taper
namespace Periodic.SharpnessTaper
open Periodic.Taper
noncomputable section
set_option maxHeartbeats 1200000

/-- Uniform witnesses that the offset three cannot be reduced. -/
theorem quartic_pair (t : ℝ) : t*t^4 + (1-t)*(1+t)^4 ≤ 11/4 := by
  have h1 := mul_nonneg (sq_nonneg (t-2/3)) (sq_nonneg (t+1))
  have h2 := sq_nonneg (t-1/2)
  linarith

theorem two_density {a l k j : ℝ} (ha : 0 < a) (hk : 100 ≤ k) (hj : j = 4*k+2) :
    (a * Real.exp (-(l*j))) * (33*(2/k)^4) ≤ density a l k j := by
  have ht : 0 ≤ 2/k := div_nonneg (by norm_num) (by linarith)
  have ht' : 2/k ≤ 1/50 := by rw [div_le_iff₀ (by linarith : 0 < k)];linarith
  have hd : 33 ≤ factor (1-2/k) :=
    le_trans (b := factor (49/50)) (by norm_num [factor])
      (factor_mono (by linarith) (by norm_num))
  unfold density cut shape level
  rw [show j-4*k = 2 by linarith, max_eq_right ht,min_eq_right (show 2/k ≤ 1 by linarith)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha.le (Real.exp_pos _).le)
  rw [mul_comm (33:ℝ)]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem two_point {a l k x j : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hu : l ≤ 1/100)
    (hk : 100 ≤ k) (hj : j = 4*k+2) (hx : 4*k ≤ x) :
    density a l k x ≤ 35 * (50/49) * (a * Real.exp (-(l*j))/k^4) * (x-4*k)^4 := by
  have he : Real.exp (-(l*x)) ≤ 50/49 * Real.exp (-(l*j)) := by
    have h1 : Real.exp (-(l*x) - (-(l*j))) ≤ Real.exp (1/50) := by
      apply Real.exp_le_exp.mpr
      rw [hj]
      nlinarith [mul_le_mul_of_nonneg_left hx hl]
    have h2 : Real.exp (1/50) ≤ 50/49 := by
      apply le_trans (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
      norm_num
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos (-(l*j))).le
    rwa [← Real.exp_add,sub_add_cancel] at h3
  have hc := cut_fourth (div_nonneg (sub_nonneg.mpr hx) (show 0 ≤ k by linarith))
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left he ha.le) hc
    (cut_mem _).1 (by positivity))
  rw [div_pow]
  exact le_of_eq (by ring)

theorem two_hat {a l k j : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hu : l ≤ 1/100)
    (hk : 100 ≤ k) (hj : j = 4*k+2) :
    mass (density a l k) (j-1) < 3/16 * density a l k j := by
  let c := 35 * (50/49) * (a * Real.exp (-(l*j))/k^4)
  have hp := density_cont a l k
  have hc : Continuous (fun t : ℝ => t*density a l k (j-1-1+t)+(1-t)*density a l k (j-1+t)) := by
    fun_prop
  have hkp : 0 < k := by linarith
  have cp : 0 < c := by unfold c; positivity
  calc
    _ ≤ ∫ _ : ℝ in (0:ℝ)..1, c * (11/4) := by
      apply intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro t ht
      rcases ht with ⟨h0,h1⟩
      have L := mul_le_mul_of_nonneg_left (two_point ha hl hu hk hj
        (show 4*k ≤ j-1-1+t by linarith)) h0
      have R := mul_le_mul_of_nonneg_left (two_point ha hl hu hk hj
        (show 4*k ≤ j-1+t by linarith)) (sub_nonneg.mpr h1)
      rw [show j-1-1+t-4*k = t by linarith] at L
      rw [show j-1+t-4*k = 1+t by linarith] at R
      have h := mul_le_mul_of_nonneg_left (quartic_pair t) cp.le
      unfold c at h ⊢
      linarith
    _ = c * (11/4) := by simp
    _ < 3/16 * density a l k j := by
      have lower := two_density (l := l) ha hk hj
      have div : 0 < a * Real.exp (-(l*j))/k^4 := by positivity
      rw [show a * Real.exp (-(l*j)) * (33*(2/k)^4) = (33*2^4)*(a * Real.exp (-(l*j))/k^4) by ring] at lower
      unfold c
      linarith

theorem offset_two {a l : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hu : l ≤ 1/100)
    {k : ℕ} (hk : 100 ≤ k) :
    heights a l k (4*k+2) < 3/32 * samples a l k (4*k+2) := by
  let j := 4*k+2
  have hj : (j:ℝ) = 4*(k:ℝ)+2 := by unfold j; norm_cast
  have h : hats a l k (j-1) < 3/16 * samples a l k j := by
    unfold hats samples
    rw [Nat.cast_sub (show 1 ≤ j by unfold j; omega),Nat.cast_one]
    exact two_hat ha hl hu (by exact_mod_cast hk) hj
  have t : heights a l k j ≤ hats a l k (j-1)/2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  change heights a l k j < 3/32 * samples a l k j
  linarith

#print axioms quartic_pair
#print axioms two_density
#print axioms two_point
#print axioms two_hat
#print axioms offset_two
end
end Periodic.SharpnessTaper
