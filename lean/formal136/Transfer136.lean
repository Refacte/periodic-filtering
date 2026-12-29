import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Filter136.Transfer
noncomputable section

theorem debit {k r : ℝ} (hk : 370 ≤ k) (hr : r = (k-21)/(k+3)) :
    20/(k-1) < (k-3)/(k-1) - r := by
  rw [hr]
  have hp : 0 < k - 1 := by linarith
  have hq : 0 < k + 3 := by linarith
  field_simp
  linarith

theorem jump {k b J w : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hj : 1/(72*k^12) ≤ b*J) (he : |w| < 1/(72*k^12)) :
    0 < (k/b)*w + k*J := by
  have h : 0 < w + b*J := by linarith only [hj,(abs_lt.mp he).1]
  rw [show (k/b)*w + k*J = k*(w + b*J)/b by field_simp]
  exact div_pos (mul_pos hk h) hb

theorem score {k c R y : ℝ} (hk : 370 ≤ k) (hc : 1 ≤ c) (hc' : c ≤ 1.000001)
    (hr : c + 577/(k-1) ≤ R) (hy : 0 < y) :
    576/k < (R+y)/c - 1 := by
  have kp : 0 < k := by linarith
  have kq : 0 < k-1 := by linarith
  have h : 576/k*c < 577/(k-1) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc' (by positivity))
    field_simp
    linarith
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (by linarith : 0 < c)]
  linarith only [h,hr,hy]

theorem trigger {c g w p : ℝ} (hc : 0 < c)
    (ht : g ≥ c*(0.047*p)) (he : g/c - 1 - w < 0.047*p) : -1 < w := by
  have u : 0.047*p ≤ g/c := (le_div_iff₀ hc).mpr (by linarith)
  linarith

theorem coherent {r g f x p e : ℝ} (h : f = x - p*e) :
    r*f + (g - r*x) = g - (r*p)*e := by
  rw [h]
  ring

theorem witness {C D g f p : ℝ} (hc : C ≤ g) (hd : f ≤ D)
    (hp : 0 ≤ p) (h : (D - 6.7809)*p ≤ C) :
    -1 ≤ (g - 1) - (f-6.7809)*p := by
  have e := mul_le_mul_of_nonneg_right hd hp
  linarith

#print axioms debit
#print axioms jump
#print axioms score
#print axioms trigger
#print axioms coherent
#print axioms witness
end
end Filter136.Transfer
