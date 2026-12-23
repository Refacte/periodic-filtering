import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter79.Panel
set_option maxHeartbeats 600000

theorem sector {x y b k s t : ℝ}
    (hb : 1 ≤ b) (hk : 0 ≤ k) (hx : 4*(k+2) ≤ x)
    (hr : |y-x| ≤ x/(64*b)) (hi : |t| ≤ x/(64*b))
    (hs : -k ≤ s) : 0 ≤ y+s ∧ |t| ≤ (y+s)/(16*b) := by
  have hp : 0 < b := by linarith
  have h : x/(64*b) ≤ x/64 := by
    rw [div_le_iff₀ (by linarith : 0 < 64*b)]
    nlinarith
  obtain ⟨l,_⟩ := abs_le.mp (hr.trans h)
  constructor
  · linarith
  · apply hi.trans
    rw [div_le_div_iff₀ (by linarith : 0 < 64*b) (by linarith : 0 < 16*b)]
    nlinarith [mul_le_mul_of_nonneg_left (show x ≤ 4*(y+s) by linarith) hp.le]

theorem projection {a e p : ℝ} (ha : 0 ≤ a) (he : e ≤ a/25)
    (h : 31*a/32-e ≤ p) : a+e ≤ 2*p := by linarith

theorem cauchyRatio {x y r : ℝ} (hr : 0 < r)
    (hx : x ≤ r/4) (hy : 3*r/4 ≤ y) : x/y ≤ 1/3 := by
  rw [div_le_iff₀ (by linarith : 0 < y)]
  linarith

theorem iteration {d h e v : ℝ} (hd : d ≤ 3*h) (he : e ≤ 31*d/50+h)
    (hh : 0 ≤ h) (hv : |v| ≤ e) : |v| ≤ 3*h := by linarith

theorem geometricBudget (n : ℕ) :
    ((2:ℝ)/3)^(4*n) ≤ (1/4:ℝ)^n ∧
    (31/50:ℝ)^(4*n) ≤ (1/4:ℝ)^n := by
  rw [pow_mul,pow_mul]
  constructor <;> apply pow_le_pow_left₀ <;> norm_num

theorem absoluteBudget {m p b : ℝ}
    (hm : m ≤ b) (hb : 1 ≤ b) (hp : 0 < p) (hu : p ≤ 1) :
    64*m*(p/(b*2^20))^2 ≤ p/2^30 := by
  have k : 0 < b := by linarith
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg p),
    mul_le_mul_of_nonneg_left (show p^2 ≤ p by nlinarith) k.le,
    mul_le_mul_of_nonneg_right (show b ≤ b^2 by nlinarith) hp.le]

#print axioms sector
#print axioms projection
#print axioms cauchyRatio
#print axioms iteration
#print axioms geometricBudget
#print axioms absoluteBudget
end Filter79.Panel
end
