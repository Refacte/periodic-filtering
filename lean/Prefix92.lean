import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Filter92.Prefix92
open Finset
set_option maxHeartbeats 1000000

/- The coordinates are counted backwards from the seam.  Coordinate i is
   the site B-(i+1), and the cost has been divided by the seam weight. -/

def energy (n : ℕ) (r : ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, (x i)^2 / r^(i+1)

def pairing (n : ℕ) (r : ℝ) (g x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, g i * x i / r^(i+1)

theorem geometric (n : ℕ) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (∑ i ∈ range n, r^(i+1)) ≤ r / (1-r) := by
  have geom (k : ℕ) :
      (∑ i ∈ range k, r^(i+1)) * (1-r) = r - r^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ r (k+1)]
      ring
  apply (le_div_iff₀ (by linarith : 0 < 1-r)).mpr
  rw [geom]
  exact sub_le_self _ (by positivity)

theorem defect (n : ℕ) {r C δ : ℝ} (hr : 0 < r) (hr1 : r < 1) (g : ℕ → ℝ)
    (hg : ∀ i ∈ range n, |g i| ≤ C * δ^2 * r^(i+1)) :
    energy n r g ≤ C^2 * δ^4 * (r/(1-r)) := by
  calc
    energy n r g ≤ ∑ i ∈ range n, C^2 * δ^4 * r^(i+1) := by
      apply sum_le_sum
      intro i hi
      apply (div_le_iff₀ (by positivity : 0 < r^(i+1))).mpr
      have h := pow_le_pow_left₀ (abs_nonneg _) (hg i hi) 2
      rw [sq_abs] at h
      exact h.trans (le_of_eq (by ring))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geometric n r hr hr1) (by positivity)

theorem scaled (n : ℕ) (r t : ℝ) (x : ℕ → ℝ) :
    energy n r (fun i => t*x i) = t^2 * energy n r x := by
  unfold energy
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem square (n : ℕ) {r : ℝ} (hr : 0 < r) (c : ℝ) (g x : ℕ → ℝ) :
    0 ≤ energy n r g + 4*c*(pairing n r g x + c * energy n r x) := by
  unfold energy pairing
  rw [mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  apply sum_nonneg
  intro i _
  exact le_trans (div_nonneg (sq_nonneg (g i+2*c*x i))
    (by positivity : 0 ≤ r^(i+1))) (le_of_eq (by ring))

theorem threshold (n : ℕ) {r c R : ℝ} (hr : 0 < r) (hc : 0 < c) (g x : ℕ → ℝ)
    (hg : energy n r g ≤ c^2 * R^2) (hx : energy n r x = R^2) :
    0 ≤ pairing n r g x + c * energy n r x := by
  have h := square n hr (c/2) g x
  apply nonneg_of_mul_nonneg_right _ hc
  rw [hx] at h ⊢
  linarith only [h, hg]

theorem outside (n : ℕ) {r R : ℝ} (hR : 0 < R) (F : (ℕ → ℝ) → ℝ)
    (radial : ∀ x t, 0 ≤ t → t ≤ 1 →
      F (fun i => t*x i) ≤ (1-t)*F 0+t*F x)
    (sphere : ∀ x, energy n r x = R^2 → F 0 ≤ F x)
    (x : ℕ → ℝ) (hx : R^2 < energy n r x) : F 0 ≤ F x := by
  have he : 0 < energy n r x := lt_trans (by positivity) hx
  let t := R / Real.sqrt (energy n r x)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := by
    apply (div_le_one (Real.sqrt_pos.mpr he)).mpr
    exact (Real.le_sqrt hR.le he.le).mpr hx.le
  have hs : energy n r (fun i => t*x i) = R^2 := by
    rw [scaled]
    unfold t
    rw [div_pow, Real.sq_sqrt he.le, div_mul_cancel₀ _ he.ne']
  have h := (sphere _ hs).trans (radial _ _ ht.le ht1)
  exact le_of_mul_le_mul_left (by linarith only [h]) ht

/-- A weighted local curvature inequality at a reference prefix, a
coordinatewise gradient bound and convexity along rays suffice to bound
all possible gains, uniformly in the number of freely optimized sites. -/
theorem quarticGain (n : ℕ) {r c R C δ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hc : 0 < c) (hR : 0 < R)
    (small : C^2 * δ^4 * (r/(1-r)) ≤ c^2 * R^2)
    (F : (ℕ → ℝ) → ℝ) (g : ℕ → ℝ)
    (hg : ∀ i ∈ range n, |g i| ≤ C * δ^2 * r^(i+1))
    (curv : ∀ x, energy n r x ≤ R^2 →
        pairing n r g x + c * energy n r x ≤ F x - F 0)
    (radial : ∀ x t, 0 ≤ t → t ≤ 1 →
        F (fun i => t*x i) ≤ (1-t)*F 0+t*F x)
    (x : ℕ → ℝ) : F 0 - F x ≤ C^2 * δ^4 * (r/(1-r)) / (4*c) := by
  have bound := defect n hr hr1 g hg
  rcases le_or_gt (energy n r x) (R^2) with hx|hx
  · apply (le_div_iff₀ (by positivity : 0 < 4*c)).mpr
    have ha := square n hr c g x
    have hb := mul_le_mul_of_nonneg_left (curv x hx) hc.le
    linarith only [ha, hb, bound]
  · have hs (y : ℕ → ℝ) (hy : energy n r y = R^2) : F 0 ≤ F y :=
      sub_nonneg.mp ((threshold n hr hc g y (bound.trans small) hy).trans (curv y hy.le))
    have h := outside n hR F radial hs x hx
    have : 0 < 1-r := by linarith
    exact le_trans (sub_nonpos.mpr h) (by positivity)

/-- Two different switch positions give a positive determinant for the
sum of the two weighted switch outer products. -/
theorem mixed (r s t a b : ℝ) (hr : 0 < r) (hst : s < t) (ha : 0 < a) (hb : 0 < b) :
    0 < (a*(1-s)^2 + b*(1-t)^2) * (a*(r*s)^2 + b*(r*t)^2)
       - (a*(1-s)*(r*s) + b*(1-t)*(r*t))^2 := by
  have h : 0 < t - s := sub_pos.mpr hst
  exact lt_of_lt_of_eq (by positivity : 0 < a*b*r^2*(t-s)^2) (by ring)

/-- Substitute the reflected ratio in a stationary prefix row. -/
theorem reflected (r z a b h : ℝ) (root : a + b*z + r*a*z^2 = 0) :
    a*(h*(r*z)^2) + b*(h*(r*z)) + r*a*h = 0 := by
  calc
    _ = (h*r)*(a+b*z+r*a*z^2) := by ring
    _ = 0 := by rw [root, mul_zero]

/-- Every change in the curvature ball with cost no higher than the
reference has weighted squared length of fourth order in the seam error. -/
theorem near (n : ℕ) {r c C δ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (g x : ℕ → ℝ) (hg : ∀ i ∈ range n, |g i| ≤ C * δ^2 * r^(i+1))
    (decrease : pairing n r g x + c * energy n r x ≤ 0) :
    energy n r x ≤ C^2 * δ^4 * (r/(1-r)) / c^2 := by
  apply (le_div_iff₀ (by positivity : 0 < c^2)).mpr
  have sq := square n hr (c/2) g x
  have ch := mul_nonpos_of_nonneg_of_nonpos hc.le decrease
  linarith only [sq, ch, defect n hr hr1 g hg]

#print axioms geometric
#print axioms defect
#print axioms scaled
#print axioms square
#print axioms threshold
#print axioms outside
#print axioms quarticGain
#print axioms mixed
#print axioms reflected
#print axioms near

end Filter92.Prefix92
end
