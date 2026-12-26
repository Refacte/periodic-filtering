import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter95.Fold95
set_option maxHeartbeats 1000000

def det (p q k l : ℝ) := (1-p)*l*p - (1-q)*k*q
def left (p q k l a b c : ℝ) := l*p*a - k*q*b + k*l*c

theorem projection (p q k l x u v : ℝ) :
    left p q k l ((1-p)*x+k*u) ((1-q)*x+l*v) (-p*u+q*v) =
    det p q k l * x := by unfold left det; ring

theorem transversality (p q k l r a b c u v w t : ℝ) :
    left p q k l (r*p*a) (r*q*a) ((1-v-w)*c-(1-u-t)*b) =
    (l*p*p-k*q*q)*r*a+k*l*((1-v-w)*c-(1-u-t)*b) := by unfold left; ring

theorem compatibility (p q k l x y z a b c : ℝ)
    (h : left p q k l a b c ≠ 0) :
    let t := left p q k l x y z / left p q k l a b c
    left p q k l (x-t*a) (y-t*b) (z-t*c) = 0 := by
  let t := left p q k l x y z / left p q k l a b c
  calc
    _ = left p q k l x y z - t * left p q k l a b c := by
      change left p q k l (x-t*a) (y-t*b) (z-t*c) = _
      unfold left
      ring
    _ = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ h).symm

theorem discriminant (c y : ℝ) :
    (2-c+c*y)^2 - 4*y = (1-y)*((2-c)^2-c^2*y) := by ring

theorem slit (w c : ℝ) (h : 1-c*w ≠ 0) :
    w*(2-c-w)/(1-c*w) = 1-(1-w)^2/(1-c*w) := by
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff h]
  ring

theorem contractionBall (x : ℝ) (hx : x ≤ 1/10^24) :
    10^15 * (3/10^42 + (10^6/10^24)*x) < 1/10^24 := by
  linarith

#print axioms projection
#print axioms transversality
#print axioms compatibility
#print axioms discriminant
#print axioms slit
#print axioms contractionBall

end Filter95.Fold95
end
