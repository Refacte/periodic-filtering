import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter80.Block
set_option maxHeartbeats 950000

theorem feasible {s t : ℝ} (hs : -(1:ℝ)/4 ≤ s) (ht : -(1:ℝ)/4 ≤ t)
    (hu : s ≤ 0) (hv : t ≤ 0) :
    |(s+t)/2|+(s-t)^2/4 ≤ 1/4 := by
  rw [abs_of_nonpos (by linarith : (s+t)/2 ≤ 0)]
  nlinarith [mul_nonneg (show 0 ≤ s+1/4 by linarith) (show 0 ≤ t+1/4 by linarith)]

theorem shift {a b w m c x y : ℝ}
    (hx : x=m-c-(a-b)/4) (hy : y=m-c+(a-b)/4)
    (hm : w*(m-c)= -(c*a+(1-c)*b)) :
    w^2*(x^2+y^2)=2*(c*a+(1-c)*b)^2+w^2*(a-b)^2/8 := by
  rw [hx,hy]
  have h := congrArg (fun z : ℝ => z^2) hm
  dsimp at h
  linear_combination 2*h

theorem cauchy {a b c : ℝ} (hc : 1/2 ≤ c) (hd : c ≤ 3/4) :
    (c*a+(1-c)*b)^2 ≤ 5/8*(a^2+b^2) := by
  have h : c^2+(1-c)^2 ≤ 5/8 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ a^2+b^2 by positivity),
    sq_nonneg (c*b-(1-c)*a)]

theorem roots {a b m w : ℝ} (hw : 3/4 ≤ w)
    (hm : (w*m)^2 ≤ 5/8*(a^2+b^2)) :
    2*m^2+(a-b)^2/8 ≤ 89/36*(a^2+b^2) := by
  have p : 9/16 ≤ w^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right p (sq_nonneg m),sq_nonneg (a+b)]

theorem split {a b u v m : ℝ} (h : a*(u-m)+b*(v-m)=0) (x : ℝ) :
    a*(x-u)^2+b*(x-v)^2 =
    a*(m-u)^2+b*(m-v)^2+(a+b)*(x-m)^2 := by
  linear_combination -2*(x-m)*h

theorem gap {u a b : ℝ} (h : u ≤ a ∨ b ≤ u) (hab : a ≤ b) (m : ℝ) :
    (m-a)*(b-m)+(a+b-2*m)*(u-m) ≤ (u-m)^2 := by
  rcases h with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (h.trans hab))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (hab.trans h)) (sub_nonneg.mpr h)]

theorem quantize {x t d : ℝ} (ht : 0 ≤ t) (hs : t ≤ x)
    (hu : x ≤ 1) (hd : x-t ≤ d) :
    (x^2/2-t^2/2)^2 ≤ 4*d^2*(x^2/2)*(1-x^2/2) := by
  have hx : 0 ≤ x := ht.trans hs
  have h : x^2/2-t^2/2 ≤ d*x := by nlinarith [mul_le_mul_of_nonneg_right hd hx]
  have p : 0 ≤ x^2/2-t^2/2 := by nlinarith
  have k := pow_le_pow_left₀ p h 2
  nlinarith [mul_nonneg (show 0 ≤ 1-x^2 by nlinarith)
    (show 0 ≤ d^2*x^2 by positivity)]

#print axioms feasible
#print axioms shift
#print axioms cauchy
#print axioms roots
#print axioms split
#print axioms gap
#print axioms quantize
end Filter80.Block
end
