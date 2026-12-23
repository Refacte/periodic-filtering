import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter80.Panel
set_option maxHeartbeats 950000

theorem adjoint (h z y u v m j a b q r s : ℝ) :
    m*z+j*u+a*(y-z-h*u-r)-q*(v-u-s) =
      (m-a)*z+a*y+(j-h*a+q-b)*u+b*u-q*v+q*s-a*r := by ring

theorem halfMoment (h u v : ℝ) :
    (h/8*(3*u+v)-h^3/24)-(h/8*(u+3*v)-h^3/24)=h*(u-v)/4 := by ring

theorem boundPanel {L x y p q : ℝ} (hl : 0 ≤ L)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 2*p ≤ L*x^2) (hq : 2*q ≤ L*y^2) :
    2*min p q ≤ L*(x+y)^2/4 := by
  rcases le_total x y with h|h
  · have k := pow_le_pow_left₀ (show 0 ≤ 2*x by linarith) (show 2*x ≤ x+y by linarith) 2
    nlinarith [min_le_left p q,mul_le_mul_of_nonneg_left k hl]
  · have k := pow_le_pow_left₀ (show 0 ≤ 2*y by linarith) (show 2*y ≤ x+y by linarith) 2
    nlinarith [min_le_right p q,mul_le_mul_of_nonneg_left k hl]

theorem quadratic {H Q B M err : ℝ} (hm : M ≤ H/12)
    (hh : Q ≤ 4*M) (he : 2*B*err ≤ Q+H/2) :
    B*err ≤ 5*H/12 := by linarith

theorem weighted {Q B M err H U : ℝ} (hm : M ≤ U)
    (hh : Q ≤ 4*(M+U)) (h : 8*U ≤ H) (he : 2*B*err ≤ Q+H) :
    B*err ≤ H := by linarith

theorem seam {x w a b c d e f : ℝ}
    (hu : x ≤ a+w*b+21*d/16)
    (hl : c+w*e-3*d/8-f ≤ x) :
    a+w*b+21*d/16-(c+w*e-3*d/8-f) =
    a-c+w*(b-e)+27*d/16+f ∧ c+w*e-3*d/8-f ≤ a+w*b+21*d/16 := by
  exact ⟨by ring,hl.trans hu⟩

#print axioms adjoint
#print axioms halfMoment
#print axioms boundPanel
#print axioms quadratic
#print axioms weighted
#print axioms seam
end Filter80.Panel
end
