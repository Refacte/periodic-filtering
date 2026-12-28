import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Filter132.Scalar
open Finset
noncomputable def error (s e : ℝ) := (s+e)/(1+s*e)
noncomputable def gain (s e : ℝ) := (1-s^2)/(1+s*e)^2

theorem support {s u e : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (he : 0 ≤ e) :
    error s e - (error s u - gain s e * u + gain s e * e) =
    s*(1-s^2)*(u-e)^2/((1+s*u)*(1+s*e)^2) := by
  have h1 : 0 < 1+s*e := by positivity
  have h2 : 0 < 1+s*u := by positivity
  unfold gain error
  field_simp
  ring

theorem upper {s u e : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (he : 0 ≤ e) (hs1 : s < 1) :
    error s u - gain s e * u + gain s e * e ≤ error s e := by
  apply sub_nonneg.mp
  rw [support hs hu he]
  have h : 0 < 1-s^2 := by nlinarith
  positivity

theorem disk_sum {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hs1 : s < 1) (hu1 : u ≤ 1) :
    (1-s^2)*u/(1-s^2*u^2) + s*(1-u^2)/(1-s^2*u^2) = error s u := by
  have hv : s*u < 1 := lt_of_le_of_lt (by nlinarith : s*u ≤ s) hs1
  have h : 0 < 1-s^2*u^2 := by
    rw [← mul_pow]
    nlinarith [mul_nonneg hs hu]
  have h2 : 0 < 1+s*u := by positivity
  unfold error
  field_simp
  ring

theorem gain_slope {s u e : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (he : 0 ≤ e)
    (hs1 : s < 1) (hu1 : u ≤ 1) :
    0 ≤ gain s e ∧ gain s e * u ≤ (1-s^2)*u/(1-s^2*u^2) := by
  have hv : s*u < 1 := lt_of_le_of_lt (by nlinarith : s*u ≤ s) hs1
  have h : 0 < 1-s^2*u^2 := by
    rw [← mul_pow]
    nlinarith [mul_nonneg hs hu]
  have hx : 0 < 1-s^2 := by nlinarith
  unfold gain
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_left (by positivity) h
  nlinarith [mul_nonneg hs he,sq_nonneg (s*e),sq_nonneg (s*u),mul_pow s u 2]

theorem sharp_reading {s u e : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (he : 0 ≤ e)
    (hs1 : s < 1) (hu1 : u ≤ 1) :
    |(1-s^2)*u/(1-s^2*u^2)-gain s e*u| + s*(1-u^2)/(1-s^2*u^2)
      + gain s e*e ≤ error s e := by
  rw [abs_of_nonneg (sub_nonneg.mpr (gain_slope hs hu he hs1 hu1).2),sub_add_eq_add_sub,
    disk_sum hs hu hs1 hu1]
  exact upper hs hu he hs1

theorem price {s e : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (he : 0 ≤ e) (he1 : e ≤ 1) :
    max s e ≤ error s e ∧ error s e ≤ s+e := by
  have hd : 0 < 1+s*e := by positivity
  unfold error
  constructor
  · rw [max_le_iff,le_div_iff₀ hd,le_div_iff₀ hd]
    constructor
    · nlinarith [mul_nonneg he (show 0 ≤ 1-s^2 by nlinarith)]
    · nlinarith [mul_nonneg hs (show 0 ≤ 1-e^2 by nlinarith)]
  · rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg (add_nonneg hs he) (mul_nonneg hs he)]

-- Left combination of the identity and shift rows in the chart,
-- before any absolute values. The inverse identity is a hypothesis.
theorem cancel {R : Type} [Ring R] (p : ℕ) (B d a : ℕ → R) (c : R)
    (h : B p + ∑ l ∈ range (p+1), B l * (c*d (p-l)) = 0) :
    B p + ∑ l ∈ range (p+1), B l * (c*a l) =
      ∑ l ∈ range (p+1), B l * (c*(a l-d (p-l))) := by
  simp only [mul_sub,sum_sub_distrib]
  rw [eq_neg_of_add_eq_zero_left h,sub_eq_add_neg,add_comm]

#print axioms support
#print axioms upper
#print axioms disk_sum
#print axioms gain_slope
#print axioms sharp_reading
#print axioms price
#print axioms cancel
end Filter132.Scalar
