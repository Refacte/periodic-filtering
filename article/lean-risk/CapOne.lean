import CapTwo
namespace Periodic.CapOne
open Taper CapRate CapRange
noncomputable section
set_option maxHeartbeats 1600000

theorem bound {l t : ℝ} (hl : l ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t) * Real.exp (l*(1-t)) * t^4 ≤ 4/27 := by
  have he : t * Real.exp (1-t) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1-t))) (Real.exp_pos (1-t)).le
    rwa [show -(1-t)+1=t by ring, ← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  have hx : (t * Real.exp (1-t))^2 ≤ 1 :=
    (pow_le_pow_left₀ (by positivity) he 2).trans_eq (one_pow _)
  have h0 := sub_nonneg.mpr ht'
  have ex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl h0)
  calc
    _ ≤ (1-t) * Real.exp (2*(1-t)) * t^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ex h0) (by positivity)
    _ = ((1-t)*t^2) * (t * Real.exp (1-t))^2 := by
      rw [two_mul, Real.exp_add]
      ring
    _ ≤ ((1-t)*t^2) * 1 := mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ 4/27 := by linarith [mul_nonneg (sq_nonneg (t-2/3)) (show 0 ≤ t+1/3 by linarith)]

def base (a l k : ℝ) := a * Real.exp (-(l*(4*k+1))) * (1/k)^4

theorem upper_point {a l k t : ℝ} (ha : 0 ≤ a) (hl : l ≤ 2) (hk : 0 < k)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t) * density a l k (4*k+t) ≤ base a l k * 35 * (4/27) := by
  have e : Real.exp (-(l*(4*k+t))) =
      Real.exp (-(l*(4*k+1))) * Real.exp (l*(1-t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [density, e, show 4*k+t-4*k=t by ring]
  calc
    _ ≤ (1-t)*(a*(Real.exp (-(l*(4*k+1))) * Real.exp (l*(1-t))) * (35*(t/k)^4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cut_fourth (by positivity))
        (by positivity)) (sub_nonneg.mpr ht')
    _ = base a l k * 35 * ((1-t) * Real.exp (l*(1-t)) * t^4) := by unfold base; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (bound hl ht ht') (by unfold base; positivity)

theorem lower_point {a l k : ℝ} (ha : 0 ≤ a) (hk : 12 ≤ k) :
    base a l k * 28 ≤ density a l k (4*k+1) := by
  have hp : 0 < k := by linarith
  have h : 1/k ≤ 1/12 := (div_le_iff₀ hp).mpr (by linarith)
  unfold density cut shape level
  rw [show 4*k+1-4*k=1 by ring,max_eq_right (show 0 ≤ 1/k by positivity),
    min_eq_right (show 1/k ≤ 1 by linarith),← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold base; positivity)
  exact (show 28 ≤ factor (11/12) by norm_num [factor]).trans
    (factor_mono (by linarith) (by norm_num))

theorem fails {a l : ℝ} {k : ℕ} (ha : 0 < a) (hl : l ≤ 2) (hk : 12 ≤ k) :
    heights a l k (4*k+1) < 3/32 * samples a l k (4*k+1) := by
  let j := 4*k+1
  have hp : 12 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk' : 0 < (k:ℝ) := by linarith
  have e : (j:ℝ) = 4*(k:ℝ)+1 := by unfold j; norm_cast
  have u : hats a l k (j-1) < 3/16 * samples a l k j := by
    unfold hats samples
    rw [Nat.cast_sub (by unfold j;omega : 1 ≤ j),Nat.cast_one,e,add_sub_cancel_right]
    have hc := density_cont a l k
    calc
      _ ≤ ∫ _ : ℝ in (0:ℝ)..1, base a l k * 35 * (4/27) := by
        apply intervalIntegral.integral_mono_on zero_le_one
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (continuous_const.intervalIntegrable _ _)
        intro t ht
        rw [density_zero hk' (show 4*(k:ℝ)-1+t ≤ 4*k by linarith [ht.2]),mul_zero,zero_add]
        exact upper_point ha.le hl hk' ht.1 ht.2
      _ = base a l k * 35 * (4/27) := by simp
      _ < _ := by
        have b : 0 < base a l k := by unfold base; positivity
        linarith [lower_point (l := l) ha.le hp]
  have t : heights a l k j ≤ hats a l k (j-1)/2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  change heights a l k j < 3/32 * samples a l k j
  linarith

theorem impossible {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (N : ℕ) :
    ¬ (∀ k ≥ N, ∀ j ≥ 4*k+1, heights a l k j = 3/32 * samples a l k j) := by
  intro h
  let k := N+12
  have hk : N ≤ k := by unfold k;omega
  have hk' : 12 ≤ k := by unfold k;omega
  obtain ⟨z,_,hu,_,hz⟩ := critical
  by_cases he : l ≤ 2
  · exact (fails ha he hk').ne (h k hk _ le_rfl)
  have ht : threshold l < 3/16 := lt_of_not_ge (fun hh => he (((hz l hl).mp hh).trans (by linarith)))
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  exact (clipped ha hl ht kp (show 5*(k:ℝ) ≤ ((5*k+1:ℕ):ℝ) by push_cast; linarith)).ne
    (h k hk _ (by omega))

#print axioms bound
#print axioms upper_point
#print axioms lower_point
#print axioms fails
#print axioms impossible
end
end Periodic.CapOne
