import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import LogStrip
namespace Periodic.LogEnergy
noncomputable section
set_option maxHeartbeats 1600000
open LogStrip

/-- Relative misfit controls absolute work even at very small flux. -/
theorem relative {u v r : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : gap u v ≤ r) (hr : r ≤ 3/5) :
    |u-v| ≤ (3/2)*r*min u v := by
  have a : 0 ≤ r := (abs_nonneg _).trans h
  have aux : Real.exp r ≤ 1+(3/2)*r := by
    have g := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (3/5:ℝ))
      (show 0 ≤ 1-5*r/3 by linarith) (show 0 ≤ 5*r/3 by linarith)
      (by ring : (1-5*r/3)+5*r/3=1)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at g
    rw [show 5*r/3*(3/5)=r by ring] at g
    have e : Real.exp (3/5) ≤ 1.9 := by
      have w := Real.exp_one_lt_d9
      have z : Real.exp (3/5)^5 < 1.9^5 := by
        rw [← Real.exp_nat_mul, show (5:ℕ)*(3/5:ℝ)=(3:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
        exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le w.le 3) (by norm_num)
      exact le_of_not_gt fun j => z.not_ge (pow_le_pow_left₀ (by norm_num) j.le 5)
    nlinarith only [g,mul_le_mul_of_nonneg_right e a]
  have k (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
      (a : Real.log x - Real.log y ≤ r) : x-y ≤ 3/2*r*y := by
    have v := (Real.exp_le_exp.mpr a).trans aux
    rw [Real.exp_sub,Real.exp_log hx,Real.exp_log hy] at v
    linarith only [(div_le_iff₀ hy).mp v]
  unfold gap at h
  rcases le_total v u with b|b
  · rw [abs_of_nonneg (sub_nonneg.mpr b), min_eq_right b]
    exact k _ _ hu hv (abs_le.mp h).2
  · rw [abs_of_nonpos (sub_nonpos.mpr b),neg_sub,min_eq_left b]
    exact k _ _ hv hu (by linarith [(abs_le.mp h).1])

theorem work {u v r x z E C : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : gap u v ≤ r) (hr : r ≤ 3/5)
    (a : u*|x| ≤ C) (b : v*|z| ≤ C)
    (energy : E ≤ |u-v| * |x-z|) : E ≤ 3*r*C := by
  have p : 0 ≤ r := (abs_nonneg _).trans h
  have j := mul_le_mul (relative hu hv h hr) (abs_sub x z) (abs_nonneg _)
    (show 0 ≤ 3/2*r*min u v by positivity)
  have t : min u v * (|x|+|z|) ≤ 2*C := by
    rw [mul_add]
    linarith only [a,b,mul_le_mul_of_nonneg_right (min_le_left u v) (abs_nonneg x),
      mul_le_mul_of_nonneg_right (min_le_right u v) (abs_nonneg z)]
  exact (energy.trans j).trans (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 3/2*r)).trans (by ring_nf; exact le_rfl))

#print axioms relative
#print axioms work
end
end Periodic.LogEnergy
