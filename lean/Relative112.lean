import Parity111
noncomputable section
namespace Filter112.Relative
set_option maxHeartbeats 2000000

-- Mean estimates after removing the zero Fourier mode.
theorem normalizedMean (v u T d R M E : ℝ)
    (hv : 0 < v) (hu : v ≤ u) (hT : 0 ≤ T)
    (hM : 0 ≤ M)
    (side : d ≤ T*u*v^2) (rim : R ≤ T*v*u)
    (small : M ≤ T*v) (mean : E ≤ d + T*v*R + 4*R*M + 4*T*v*M^2) :
    E / v^2 ≤ (T+5*T^2+4*T^3)*u := by
  have h : 0 ≤ u := by linarith
  have h1 := mul_le_mul_of_nonneg_left rim (show 0 ≤ T*v by positivity)
  have h2 := mul_le_mul rim small hM (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM small 2)
    (show 0 ≤ 4*T*v by positivity)
  have h4 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 4*T^3*v^2 by positivity)
  rw [div_le_iff₀ (by positivity : 0 < v^2)]
  linarith

-- The product survives the averaging. Keeping the two complex factors separate
-- is essential for holomorphic mesh dependence.
theorem complexMean (μ E L U s z w p a b c : ℂ)
    (hs : s^2 = 1) (hw : z*w=1)
    (h : μ + (-Complex.I*p*s*L*z)*(s*U*w)*E + a + b + c = 0) :
    ‖μ - Complex.I*p*L*U*E‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  rw [Filter111.Parity.crossMode s L U z w p hs hw] at h
  apply Filter111.Parity.probeMean
  linear_combination h

theorem observed (v u T d R m : ℝ)
    (hv : 0 < v) (mean : m/v^2 ≤ T*u)
    (side : d ≤ T*u*v^2) (rim : R ≤ T*v^2*u) :
    (m + R + d)/v^2 ≤ 3*T*u := by
  have hp : 0 < v^2 := by positivity
  rw [div_le_iff₀ hp] at mean ⊢
  linarith

#print axioms normalizedMean
#print axioms complexMean
#print axioms observed
end Filter112.Relative
end
