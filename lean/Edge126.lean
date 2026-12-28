import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Filter126.Edge

theorem variance (l q s : ℝ) (h : s ≤ l^2) :
    s - 2*l*q + l^2 ≤ 2*l*(l-q) := by linarith

theorem weighted (l q v w g : ℝ) (hq : q ≤ l)
    (hv : 2500 ≤ v) (hv' : v ≤ 3000) (hw : 2500 ≤ w)
    (hg : |g-v*(l-q)| ≤ (l-q)/10) :
    l-2*(l-q) ≤ l-g/w ∧ l-g/w ≤ l := by
  have hw' : 0 < w := by linarith
  have hlo : 0 ≤ g := by
    nlinarith [(abs_le.mp hg).1, mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hq)]
  have hhi : g/w ≤ 2*(l-q) := by
    rw [div_le_iff₀ hw']
    nlinarith [(abs_le.mp hg).2, mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hq),
      mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hq)]
  constructor
  · linarith
  · exact sub_le_self _ (div_nonneg hlo hw'.le)

theorem defect (a b c x y : ℝ) :
    (a+b+c)*x^2 - c*(x-y)^2 = a*x^2 + b*x^2 + 2*c*x*y - c*y^2 := by ring

theorem edge_cost (s x y e r : ℝ) (hs : 0 < s) (hx : 0 ≤ x) (hxy : x+y=1)
    (he : y ≤ 4*s^2*e) (hr : s*x + s^3*e/20 ≤ r) :
    s/80 ≤ r := by
  nlinarith [mul_le_mul_of_nonneg_left he hs.le, congrArg (fun a : ℝ => s*a) hxy,
    mul_nonneg hs.le hx]

theorem spectral_transfer (a l μ v : ℝ) (ha : 0 < a)
    (h : v-l ≤ 10/a) (hi : v-2*(v-l)-1/a ≤ μ) (hu : μ ≤ v+1/a) :
    |μ-l| ≤ 30/a := by
  rw [abs_le]
  have hh := one_div_pos.mpr ha
  rw [div_eq_mul_one_div (10 : ℝ)] at h
  rw [div_eq_mul_one_div (30 : ℝ)]
  constructor <;> linarith

#print axioms variance
#print axioms weighted
#print axioms defect
#print axioms edge_cost
#print axioms spectral_transfer
end Filter126.Edge
