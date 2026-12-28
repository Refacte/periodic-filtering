import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Filter128.Transfer

theorem first (a b x y r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 2)
    (hx : x ≤ 0.004) (hy : y ≤ 0.004) (hr : r ≤ 0.1) :
    a*x+b*y+1.087*r < 1.087 := by
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem signs (w x y z e : ℝ) (he : e ≤ 6.33)
    (hw : 28.55057-0.000000358-8.27/10^15*e ≤ w)
    (hx : 28.28403-0.000117-1.031/10^10*e ≤ x)
    (hy : 28.02452-0.03805-1.281/10^6*e ≤ y)
    (hz : 27.77181-12.765-1.584/10^2*e ≤ z) :
    28.54 < w ∧ 28.28 < x ∧ 27.98 < y ∧ 14.90 < z := by
  norm_num at he hw hx hy hz
  exact ⟨by linarith only [he,hw],by linarith only [he,hx],
    by linarith only [he,hy],by linarith only [he,hz]⟩

theorem price (R T F U E δ : ℝ) (hr : 0 ≤ R) (ht : 0 ≤ T) (hf : 0 ≤ F)
    (hu : U ≤ 294000*R+143*T)
    (hd : δ ≤ 2/10^30*(3.38*R+1.359*U+F))
    (he : E ≤ 77000000*3.38*R+59120*1.359*U+3.94*F+δ) :
    E ≤ 23900000000*R+11500000*T+4*F := by linarith

theorem mean (R T F E : ℝ) (hr : R ≤ 1.68) (ht : T ≤ 30) (hf : F ≤ 100)
    (he : E ≤ 23900000000*R+11500000*T+4*F) :
    E < 40500000000 := by linarith

theorem second_difference (x d t y j : ℝ) (ht : 0 < t) (hx : t ≤ x)
    (hd : d < -1) (hy : y = x*d-j) (hj : 0 ≤ j) : y < -t := by
  have hp : 0 < x := ht.trans_le hx
  nlinarith [mul_lt_mul_of_pos_left hd hp]

theorem prefix_cost (a b c : ℝ) (ha : 0.65 < a) (hb : 0.62 < b) (hc : 0.55 < c) :
    1.10 < a^2+b^2+c^2 := by nlinarith

#print axioms first
#print axioms signs
#print axioms price
#print axioms mean
#print axioms second_difference
#print axioms prefix_cost
end Filter128.Transfer
