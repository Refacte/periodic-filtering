import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Periodic.SpanCharge
noncomputable section
set_option maxHeartbeats 2600000

/-- Integrated comparison polynomials after dividing twice the absolute
trial kernel by the curvature floor. -/
def inner (h a : ℝ) : ℝ := h*a^2/2 - a^3/3
def outer (h a : ℝ) : ℝ := h*a^2/2 + a^3/3
def beyond (h z a : ℝ) : ℝ := outer h (z+a) - outer h z

theorem strip (h k a : ℝ) :
    inner h a + outer k a = (h+k)*a^2/2 := by
  unfold inner outer
  ring

theorem overlap {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (a b : ℝ) :
    (h+k)*(a+b)^2/4 ≤ inner h a + outer k a + (inner k b + outer h b) := by
  rw [strip,strip]
  linarith only [mul_nonneg (add_nonneg hh hk) (sq_nonneg (a-b))]

theorem separated {h k z : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hz : 0 ≤ z) :
    (h+k)*(h^2+k^2)/2 ≤ h^3/6 + beyond k z h + k^3/6 + beyond h z k := by
  unfold beyond outer
  linarith only [mul_nonneg hz (sq_nonneg (h+k)),
    mul_nonneg (sq_nonneg z) (add_nonneg hh hk)]

theorem disjoint {h k z : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hz : 0 ≤ z) :
    (h+k)*(h+k)^2/4 ≤ h^3/6 + beyond k z h + k^3/6 + beyond h z k := by
  apply le_trans _ (separated hh hk hz)
  linarith only [mul_nonneg (add_nonneg hh hk) (sq_nonneg (h-k))]

theorem empty (h : ℝ) : h^3/6+h^3/12 = h*h^2/4 := by ring

theorem nested {h a b : ℝ} (len : a+b ≤ h) :
    h*(a+b)^2/6 ≤ inner h a + inner h b := by
  unfold inner
  linarith only [mul_nonneg (sub_nonneg.mpr len)
    (add_nonneg (sq_nonneg (a-b)) (add_nonneg (sq_nonneg a) (sq_nonneg b)))]

theorem external {h a b : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    h*(a+b)^2/4 ≤ outer h a + outer h b := by
  unfold outer
  linarith only [mul_nonneg hh (sq_nonneg (a-b)),pow_nonneg ha 3,pow_nonneg hb 3]

theorem cubeCap {u : ℝ} (hu : u^3 = 2) : 0 ≤ u ∧ (u-1)/2 ≤ 1/6 := by
  have h : 0 ≤ u := by
    by_contra! h
    linarith only [mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg u),hu]
  refine ⟨h,?_⟩
  by_contra! t
  have k : 4/3 < u := by linarith
  have z : (4/3:ℝ)^3 < u^3 := pow_lt_pow_left₀ k (by norm_num) (by decide)
  linarith only [hu,z]

theorem mixedIdentity {u : ℝ} (hu : u^3 = 2) (h a b : ℝ) :
    inner h a + outer h b - (u-1)/2*h*(a+b)^2 =
      (a+b-u*a)^2*(2*(a+b)+u*a)/6 +
      (h-a)*((a-b)^2/4+(1/4-(u-1)/2)*(a+b)^2) := by
  unfold inner outer
  linarith only [congrArg (fun x : ℝ => x*a^3) hu]

theorem mixed {u h a b : ℝ} (hu : u^3 = 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (len : a ≤ h) :
    (u-1)/2*h*(a+b)^2 ≤ inner h a + outer h b := by
  rw [← sub_nonneg,mixedIdentity hu]
  have cap := cubeCap hu
  have up : 0 ≤ u := cap.1
  have e : 0 ≤ 1/4-(u-1)/2 := by linarith [cap.2]
  have f : 0 ≤ h-a := sub_nonneg.mpr len
  positivity

theorem sharp {u h : ℝ} (hu : u^3 = 2) :
    inner h h + outer h ((u-1)*h) = (u-1)/2*h*(h+(u-1)*h)^2 := by
  apply sub_eq_zero.mp
  rw [mixedIdentity hu]
  ring

#print axioms strip
#print axioms overlap
#print axioms separated
#print axioms disjoint
#print axioms empty
#print axioms nested
#print axioms external
#print axioms cubeCap
#print axioms mixedIdentity
#print axioms mixed
#print axioms sharp
end
end Periodic.SpanCharge
