import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter80.Hermite
set_option maxHeartbeats 950000

theorem reach {h u v z y w : ℝ} (hw : 2*w = h+u-v) :
    (v-u)^2+4*|y-z-h*(u+v)/2| ≤ h^2 ↔ |y-z-h*(u+v)/2| ≤ w*(h-w) := by
  have e : (v-u)^2 = h^2 - 4*w*(h-w) := by
    rw [show v-u=h-2*w by linarith]
    ring
  rw [e]
  constructor <;> intro k <;> linarith

theorem locate {h w m d : ℝ} (hw : 0 < w) (hm : d = w*(2*m-h))
    (hd : |d| ≤ w*(h-w)) :
    0 ≤ m-w/2 ∧ m+w/2 ≤ h := by
  obtain ⟨lo,hi⟩ := abs_le.mp hd
  constructor
  · by_contra! hneg
    nlinarith [mul_neg_of_pos_of_neg hw hneg]
  · by_contra! hneg
    nlinarith [mul_lt_mul_of_pos_left hneg hw]

theorem profile {h u v z y w m : ℝ} (hw : 2*w = h+u-v)
    (hm : y-z-h*(u+v)/2 = w*(2*m-h)) :
    u+h-2*w=v ∧ z+h*u+h^2/2-(h-(m-w/2))^2+(h-(m+w/2))^2=y := by
  constructor
  · linarith
  · nlinarith [congrArg (fun b : ℝ => h*b) hw]

theorem empty {h u v z y : ℝ} (hw : 0 = h+u-v)
    (hd : |y-z-h*(u+v)/2| ≤ 0) :
    v=u+h ∧ y=z+h*u+h^2/2 := by
  obtain ⟨l,r⟩ := abs_le.mp hd
  constructor
  · linarith
  · rw [show v=u+h by linarith] at l r
    linarith

theorem retract {h a d t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hd : t*(a^2+4*|d|) ≤ h^2) : (t*a)^2+4*|t*d| ≤ h^2 := by
  rw [abs_mul,abs_of_nonneg ht]
  nlinarith [mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith) (sq_nonneg a)]

theorem extremal {k b g : ℝ} (hg : |g| ≤ 1) (hb : k*b=|k|) :
    k*(g-b) ≤ 0 := by
  have j := mul_le_mul_of_nonneg_left hg (abs_nonneg k)
  rw [← abs_mul] at j
  nlinarith [le_abs_self (k*g)]

theorem rest (h : ℝ) :
    h^3/6-((h-h/4)^3-(h-3*h/4)^3)/3=h^3/32 := by ring

#print axioms reach
#print axioms locate
#print axioms profile
#print axioms empty
#print axioms retract
#print axioms extremal
#print axioms rest
end Filter80.Hermite
end
