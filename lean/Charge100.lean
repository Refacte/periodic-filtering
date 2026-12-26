import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace Filter100.Charge100
set_option maxHeartbeats 1600000

theorem foldDet (h u g k r s t a : ℝ) (h0 : h ≠ 0) :
    u * (a * t - k * s) - h * (u * a / h * t - k * r) +
      g * (u * a / h * s - a * r) =
        h * (k - a * g / h) * (r - u * s / h) := by
  field_simp
  ring

theorem collarDistance (a b x y : ℝ) (hx : 0 ≤ a*x + b*y) :
    ((a-x)^2 + (b-y)^2)^2 ≤
      (a^2 - b^2 - (x^2 - y^2))^2 + (2*a*b - 2*x*y)^2 := by
  have h := mul_nonneg hx (add_nonneg (sq_nonneg (a-x)) (sq_nonneg (b-y)))
  linear_combination 4*h

theorem slitLoss (m v b s : ℝ) (hm : 0 ≤ m) (hv : 0 ≤ v) (hs : 0 < s)
    (h1 : 2*v ≤ s^2) (h2 : 4*m*v ≤ b*s^3) :
    2*m*v/(s^3*(1-v/s^2)) ≤ b := by
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_left
    (le_trans (by positivity : 0 ≤ 4*m*v) h2) (by positivity : 0 < s^3)
  have h3 : v/s^2 ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < s^2)).2
    linarith
  apply (div_le_iff₀ (mul_pos (by positivity : 0 < s^3)
    (by linarith : 0 < 1-v/s^2))).2
  linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ b*s^3 by positivity)]

theorem shiftedCharge (A B C D m q : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hq : 0 < q) (h : B ≤ q*A) (hcd : D ≤ 1-m/q)
    (hc : C ≤ -m*A + D*B) (hm : m ≤ q) (hm2 : q ≤ 2*m) : C ≤ 0 := by
  have h0 : 0 ≤ 1 - m/q := by
    have : m/q ≤ 1 := by simpa using (div_le_iff₀ hq).2 (by simpa)
    linarith
  calc
    C ≤ -m*A + D*B := hc
    _ ≤ -m*A + (1-m/q)*B := add_le_add_right (mul_le_mul_of_nonneg_right hcd hb) _
    _ ≤ -m*A + (1-m/q)*(q*A) := add_le_add_right (mul_le_mul_of_nonneg_left h h0) _
    _ = (q-2*m)*A := by field_simp; ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ha

theorem sumCharge {ι : Type*} (S : Finset ι) (u v : ι → ℝ)
    (l r m p : ℝ) (hm : 0 ≤ m) (hp : 0 ≤ p)
    (hl : l*(∑ i ∈ S, u i) ≤ ∑ i ∈ S, v i)
    (hr : (∑ i ∈ S, v i) ≤ r*(∑ i ∈ S, u i)) :
    (∑ i ∈ S, (m*(l*u i-v i)+p*(v i-r*u i))) ≤ 0 := by
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib,
    sum_sub_distrib, ← mul_sum, ← mul_sum]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr hl))
    (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hr))

theorem mixedKernel (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) :
    9/25 ≤ 1+x*y-(16/25)*(x+y) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]

theorem jacobian (x y a α : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (h : α ≤ 291/1000) (hx' : x ≤ 1) (hy' : y ≤ 1) :
    4/5*a + 9/25 ≤
      (2 - 3*(14/100) - 2*α - 2*α/3)*a + 1+x*y - α/3*(2+44/10)*(x+y) := by
  have h1 : 4/5 ≤ 2 - 3*(14/100) - 2*α - 2*α/3 := by linarith
  have h2 : α/3*(2+44/10) ≤ 16/25 := by linarith
  linarith [mul_le_mul_of_nonneg_right h1 ha, mixedKernel x y hx hy hx' hy',
    mul_le_mul_of_nonneg_right h2 (add_nonneg hx hy)]

#print axioms foldDet
#print axioms collarDistance
#print axioms slitLoss
#print axioms shiftedCharge
#print axioms sumCharge
#print axioms mixedKernel
#print axioms jacobian

end Filter100.Charge100
end
