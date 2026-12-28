import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Filter124.Print

theorem unique (p q x e d : ℝ) (hp : |p-x| ≤ e) (hq : |q-x| ≤ e)
    (hs : p ≠ q → d ≤ |p-q|) (hd : 2*e < d) : p = q := by
  by_contra h
  have ha := abs_sub_le p x q
  rw [abs_sub_comm x q] at ha
  linarith [hs h]

theorem horner (r x y : ℝ) (hr : 0 ≤ r) (hx : x ≤ 10*r)
    (hy : y ≤ 0.027*x + 6*r) : y ≤ 10*r := by linarith

theorem restrict_row (g c t : ℝ) (hc : c ≤ 58733) (ht : t ≤ 88000)
    (hg : g ≤ c + (6381510 * 2048 / 10^12)*t) : g < 60000 := by linarith

-- Scale all charges by 10^1120 before applying the bound.
theorem price (j o f d e : ℝ)
    (hj : j ≤ 1.4 * (560*4/10^30 + 1.11^2 * 2800000/10^10))
    (ho : o ≤ 90/10^10) (hf : f ≤ 1) (hd : d ≤ max j (max o f))
    (he : e ≤ 77000000*o + 60000*j + 4.008*f + 0.08*d + 0.1) :
    e < 34 := by
  have hh : d ≤ 1 := hd.trans (max_le (by linarith) (max_le (by linarith) hf))
  linarith

theorem error (r x t p e : ℝ)
    (hp : 0 < p) (ht : p ≤ |t|) (he : 0 ≤ e)
    (hx : |x-r*t| ≤ e*p) : |x/t-r| ≤ e := by
  have ht' : t ≠ 0 := abs_pos.mp (hp.trans_le ht)
  rw [show x/t-r = (x-r*t)/t by field_simp,abs_div,div_le_iff₀ (hp.trans_le ht)]
  exact hx.trans (mul_le_mul_of_nonneg_left ht he)

#print axioms unique
#print axioms horner
#print axioms restrict_row
#print axioms price
#print axioms error
end Filter124.Print
