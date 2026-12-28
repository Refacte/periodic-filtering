import Slit113
open MeasureTheory
noncomputable section
namespace Filter113.Integral
set_option maxHeartbeats 2500000

-- Outer integral is parametrized once on [0,1], with orientation in its integrand.
theorem outer (g : ℝ → ℂ) (k : ℕ) (d w : ℝ) (hd : 0 < d) (h1 : d ≤ 1)
    (h : ∀ x ∈ Set.Ioc (0:ℝ) 1, ‖g x‖ ≤ Real.exp w/(1+d)^k) :
    ‖∫ t in (0:ℝ)..1, g t‖ ≤ Real.exp (w-(k:ℝ)*d/2) := by
  apply (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall h) intervalIntegrable_const).trans
  rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have hp : 0 < 1+d := by linarith
  rw [← Real.exp_log hp, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (Slit.logLower d hd.le h1) (Nat.cast_nonneg (α := ℝ) k)]

-- Complex contours reduced to three integrals. The contour identity is a hypothesis.
theorem afterCuts (B : ℕ → ℝ) (A K L T D d w : ℝ) (N : ℕ)
    (hA : 0 < A) (hK : 0 ≤ K) (hL : K < L) (hd : 0 < d) (h1 : d ≤ 1)
    (hN : 1 ≤ N) (ht : 0 ≤ T) (hD : 4*D ≤ (N:ℝ))
    (threshold : w ≤ (N:ℝ)*d/4) (budget : 32*T+64/d^2 < (N:ℝ)*(L-K))
    (contour : ∀ k ≥ N, ∃ l r g : ℝ → ℂ,
      ((A^k*B (k+1)/(k.factorial:ℝ) - (K-(-1:ℝ)^k*L)/(k:ℝ) : ℝ) : ℂ) =
      (∫ u in (0:ℝ)..d, l u) + (∫ u in (0:ℝ)..d, r u) + (∫ u in (0:ℝ)..1, g u) ∧
      (∀ u ∈ Set.Ioc 0 d, ‖l u‖ ≤ T*u*Real.exp (D*u)/(1+u)^(k+1)) ∧
      (∀ u ∈ Set.Ioc 0 d, ‖r u‖ ≤ T*u*Real.exp (D*u)/(1+u)^(k+1)) ∧
      (∀ u ∈ Set.Ioc (0:ℝ) 1, ‖g u‖ ≤ Real.exp w/(1+d)^k)) :
    ∀ n ≥ N+1, 0 < (-1:ℝ)^n*B n := by
  apply Filter112.Weighted.fromWeightedSlits B A K L T d w N hA hK hL hd hN threshold budget
  intro k hk
  obtain ⟨l,r,g,eq,hl,hr,hg⟩ := contour k hk
  have hk' : 0 < k := by omega
  have hD' := hD.trans (Nat.cast_le.mpr hk)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, eq]
  apply (norm_add_le _ _).trans
  apply add_le_add _ (outer g k d w hd h1 hg)
  apply (norm_add_le _ _).trans
  apply (add_le_add (Slit.oneCut l k D d T hk' hD' hd.le h1 ht hl)
    (Slit.oneCut r k D d T hk' hD' hd.le h1 ht hr)).trans
  apply le_of_eq
  ring

#print axioms outer
#print axioms afterCuts
end Filter113.Integral
end
