import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Filter135.Uniform
noncomputable section
set_option maxHeartbeats 1600000

theorem first_unresolved (A W : ℝ) :
    (W * A / 369) * (369/370) = W * A / 370 := by ring

theorem comparison (x g u : ℝ) (xl : 6.74201689 < x) (xu : x < 6.74201690)
    (gl : 0 ≤ g) (gu : g < 2 / 10^67) (lo : 5.52694 < u) :
    x+g-2.30*u < -5.96 ∧ 19.45 < x+g+2.30*u := by
  constructor <;> linarith

theorem tail_step (p h t : ℝ) (hp : p < 1 / 10^24)
    (hh : h ≤ 1/1000) (ht : t ≤ p + 0.89*h) : t < 1/1000 := by
  linarith

theorem raw_radius (K : ℝ) (hk : 270 ≤ K) :
    1.155^2*(24*K+1) < 0.585^2*0.699^2*(192*K) := by linarith

theorem series_factor (K : ℝ) (hk : 270 ≤ K) :
    192*K < 18 * (11*K-34) := by linarith

def poly (k : ℕ) : ℝ :=
  19*10^15*((k:ℝ)+1)^34/12^33

theorem poly_step (k : ℕ) (hk : 270 ≤ k) : poly (k+1) ≤ 2*poly k := by
  have kn : (270:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have h : ((k:ℝ)+1)+1 ≤ 1.004*((k:ℝ)+1) := by linarith
  have h1 := pow_le_pow_left₀ (by positivity) h 34
  rw [mul_pow] at h1
  have h2 : (1.004:ℝ)^34 ≤ 2 := by norm_num
  have step := h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  unfold poly
  rw [Nat.cast_add, Nat.cast_one]
  linarith

theorem poly_bound (k : ℕ) (hk : 270 ≤ k) : poly k < 2^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show 270 = (90:ℕ)*3 by rfl, pow_mul]
    norm_num [poly]
  | succ i hi ih =>
    rw [pow_succ]
    exact lt_of_le_of_lt (poly_step i hi) (by linarith)

theorem scaled (k : ℕ) (hk : 270 ≤ k) :
    19*10^15*((k:ℝ)+1)*(192*(k:ℝ)/2450)^33 *
    (57700*0.585^24)^k < (1/3:ℝ)^k := by
  have r : 192*(k:ℝ)/2450 ≤ ((k:ℝ)+1)/12 := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r 33)
    (show 0 ≤ 19*10^15*((k:ℝ)+1) by positivity)
  have h1 : 19*10^15*((k:ℝ)+1)*(192*(k:ℝ)/2450)^33 < 2^k := by
    apply lt_of_le_of_lt _ (poly_bound k hk)
    unfold poly
    convert h using 1
    ring
  have c : (57700*0.585^24:ℝ) ≤ 1/6 := by norm_num
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 (by positivity))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) k

#print axioms first_unresolved
#print axioms comparison
#print axioms tail_step
#print axioms raw_radius
#print axioms series_factor
#print axioms poly_step
#print axioms poly_bound
#print axioms scaled
end
end Filter135.Uniform
