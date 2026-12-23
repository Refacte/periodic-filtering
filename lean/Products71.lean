import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two extrapolation bounds in the first-contact proof.
The analytic secant comparison is separate. -/
namespace Filter71.Products
set_option maxHeartbeats 1600000

theorem previous {d p : ℝ} (hd : 0 ≤ d) (hp : p^2 = 3+2*d) :
    9/(3+d)^2 - (3+d)^2/16 < (817/1000)*2*(2-p) := by
  let r : ℝ := 817/1000
  let m := (3+d)^2
  let B := 64*r*m-144+m^2
  have hm : 0 < m := by unfold m; positivity
  have hb : 0 < B := by
    have h : 9 ≤ m := by unfold m; nlinarith
    unfold B r
    linarith [sq_nonneg m]
  have h0 : 0 < B^2 - (32*r*m)^2*(3+2*d) := by
    unfold B m r
    ring_nf
    positivity
  rw [← hp, ← mul_pow] at h0
  have h1 : 32*r*m*p < B := by
    by_contra! h
    nlinarith only [h0, mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 32*r*m*p+B by linarith only [h,hb])]
  change 9/m - m/16 < r*2*(2-p)
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hm]
  unfold B at h1
  have h2 := sub_pos.mpr h1
  have eq : 64*r*m-144+m^2-32*r*m*p = 16*((r*2*(2-p)+m/16)*m-9) := by ring
  rw [eq] at h2
  exact sub_pos.mp (pos_of_mul_pos_right h2 (by norm_num))

theorem following {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/2) :
    (817/1000)*(5/4+d)*(11/4+d) <
      ((9/2)/(5/2-d))^2 - (5/2-d)^2/16 := by
  let x := d-1/5
  have a : 0 < 557527/2500000 + 201917/125000*x + 2694273/25000*x^2 +
      7384/625*x^3 - 1759/125*x^4 := by
    have l : -1/5 ≤ x := by unfold x; linarith
    have h : x ≤ 3/10 := by unfold x; linarith
    have b : 0 ≤ 9/100-x^2 := by nlinarith
    linarith only [mul_nonneg (sq_nonneg x) b, mul_nonneg (sq_nonneg x)
      (show 0 ≤ x+1/5 by linarith), sq_nonneg (x+1/100), sq_nonneg x]
  unfold x at a
  rw [lt_sub_iff_add_lt, div_pow, lt_div_iff₀ (sq_pos_of_pos (show 0 < 5/2-d by linarith))]
  linarith only [a]

theorem clipped {d h : ℝ} (hl : 1/4 ≤ d) (hu : d ≤ 1/2)
    (hh : h^2 = 3*(1-d)) (hn : 0 ≤ h) :
    3*(3-h) ≤ (5/4+d)*(11/4+d) := by
  have a : 9/5-6*d/5 ≤ h := by
    by_contra! z
    nlinarith [mul_pos (sub_pos.mpr z) (show 0 < 9/5-6*d/5+h by linarith),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  nlinarith [sq_nonneg (d-1/4)]

#print axioms previous
#print axioms following
#print axioms clipped
end Filter71.Products
