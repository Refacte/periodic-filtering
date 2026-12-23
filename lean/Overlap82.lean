import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter82.Overlap82
set_option maxHeartbeats 1200000

theorem jointJump (l r q p u v : ℝ) :
    (p+q)*u+(l+r)*v = p*u+l*v+q*u+r*v := by ring

theorem sharedCharge (x y : ℝ) :
    max 0 (-(x+y)) ≤ max 0 (-x) + max 0 (-y) := by
  exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (by rw [neg_add]; exact add_le_add (le_max_right _ _) (le_max_right _ _))

theorem cycleCost {h m r p k t e c b f : ℝ}
    (hd : 0 ≤ t) (hs : h ≤ k+t*b) (hm : m-e*p ≤ r)
    (hk : k ≤ (1+p)*m+(1/8+2*c)*p) (hb : b ≤ p*f) :
    h ≤ r+p*(m+1/8+2*c+e+t*f) := by
  linarith [mul_le_mul_of_nonneg_left hb hd]

theorem geometricSplit (p a b c : ℝ) :
    p*(1-a)+p*(a-b)+p*(b-c)=p*(1-c) := by ring

theorem profileFold (r x y d : ℝ) :
    r*(x+r*y)+r^2*d=r*x+r^2*(y+d) := by ring

theorem taperIdentity (p a b x y : ℝ) :
    p*(1-b)*x+p*b*y=p*((1-a)*x+a*y)+p*(a-b)*(x-y) := by ring

theorem productResidual (x y u v p a b : ℝ) :
    (1-p)*x+p*y+2*a*(v-u)+b =
      x+(p*(y-x)+2*a*(v-u)+b) := by ring

theorem youngGuard {x y z : ℝ} (h : z^2 ≤ x*y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    z ≤ x/100+25*y := by
  by_contra! ht
  nlinarith [sq_nonneg (x/100-25*y),
    mul_pos (sub_pos.mpr ht) (show 0 < z+(x/100+25*y) by linarith)]

theorem cubicPartition (t : ℝ) :
    1-(3*t^2-2*t^3)=3*(1-t)^2-2*(1-t)^3 := by ring

theorem cubicRange {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ 3*t^2-2*t^3 ∧ 3*t^2-2*t^3 ≤ 1 := by
  constructor
  · nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hu)]
  · nlinarith [mul_nonneg ht (sq_nonneg (1-t)), sq_nonneg (1-t)]

theorem terminalBudget {r b h t c s e : ℝ} (hb : 0 < b)
    (ht : h ≤ t) (hp : t ≤ r + c*e/b^2+s*r/b^2)
    (he : 3*e ≤ 8*r) (hc : 0 ≤ c) :
    h ≤ (1+(8*c/3+s)/b^2)*r := by
  apply le_trans ht
  apply le_trans hp
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left he hc]

theorem panelCost {p j c e z g : ℝ} (hj : 0 < j)
    (hg : g ≤ 16*c/3) (hz : z ≤ c+2*e)
    (hp : p ≤ z+(2*z+6*g+34*c)/j^2) :
    p ≤ (1+68/j^2)*c+(2+4/j^2)*e := by
  refine hp.trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg j)]

theorem momentRepair (mass moment goal : ℝ) :
    mass + (1-mass-(goal-moment)) + (goal-moment)=1 ∧
    moment+(goal-moment)=goal := by constructor <;> ring

#print axioms jointJump
#print axioms sharedCharge
#print axioms cycleCost
#print axioms geometricSplit
#print axioms profileFold
#print axioms taperIdentity
#print axioms productResidual
#print axioms youngGuard
#print axioms cubicPartition
#print axioms cubicRange
#print axioms terminalBudget
#print axioms panelCost
#print axioms momentRepair

end Filter82.Overlap82
end
