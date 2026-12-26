import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter93.Quartic
set_option maxHeartbeats 2400000

/- Twice differentiate the local quadratic coefficient l^2/|k| along
   the displacement.  With d = u', h = u'', p = k', t = k'',
   the twelve-fold fourth coefficient is the following quotient
   after removing the common factor 1/|k|. -/
theorem switchFourth (l j k E L : ℝ) (hk : k ≠ 0) :
    let d := -l/k
    let h := -(2*j*d+E*d^2)/k
    let p := j+E*d
    let t := E*h-L*E*d^2
    2*(j*d)^2 + 2*l*j*h - 4*l*j*d*p/k + l^2*(2*p^2/k^2-t/k)
      = 12*(l^2*(j/k-E*l/(2*k^2))^2+L*E*l^4/(12*k^3)) := by
  dsimp
  field_simp
  ring

/- Tangent subtraction for the moving-root quartic and its mixed part. -/
theorem quarticTangent (x u h v k : ℝ) :
    (x+h)^2*(u+v)^2 + k*(x+h)^4 - (x^2*u^2+k*x^4)
       - (2*x*h*u^2+2*x^2*u*v+4*k*x^3*h)
      = h^2*(u+v)^2+2*h*x*(v^2+2*v*u)+x^2*v^2
         +k*h^2*(h^2+4*h*x+6*x^2) := by ring

theorem cubicMixed (x u y v h t j w : ℝ) :
    2*(x+h)*(y+j)*(u+t)+(x+h)^2*(v+w)
      -(2*x*y*u+x^2*v)-(2*(x*j+y*h)*u+2*x*h*v+2*x*y*t+x^2*w)
      = 2*h*j*(t+u)+h^2*(w+v)+2*(j*x+h*y)*t+2*h*x*w := by ring

theorem orbitCubic (x β γ : ℝ) :
    x*(2*β^2-γ)-2*β^2*x^2+γ*x^3
     = γ*(x^3-x)-2*β*(β*(x^2-x)) := by ring

theorem commonFourth (Q C D x y z : ℝ) :
    Q*(y^2+x*z+z*x)+C*(x*x*y+x*y*x+y*x*x)+D*(x*x*x*x)
     = D*x^4+3*C*x^2*y+Q*(y^2+2*x*z) := by ring

/- H is the constant positive quadratic form; the cross identity
   encodes H(v,w)=g(w), so v solves the linearized system. -/
theorem movement {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : V → ℝ) (g : V → ℝ) (v : V) (d : ℝ)
    (pos : ∀ x, 0 ≤ H x) (zero : H 0 = 0)
    (cross : ∀ x, H (x+d • v) = H x + 2*d*g x + d^2*H v) :
    (∀ x, -(d^2*H v)/2 ≤ H x/2+d*g x) ∧
    ∃ x, H x/2+d*g x = -(d^2*H v)/2 := by
  constructor
  · intro x
    linarith [pos (x+d • v), cross x]
  · refine ⟨-(d • v), ?_⟩
    have h := cross (-(d • v))
    rw [neg_add_cancel, zero] at h
    linarith

theorem extractedTau (J σ α D g f : ℝ) (hj : J ≠ 0) :
    J*(α*σ^2-(D*σ^2/2+g*σ+f)/J) + (-J*σ)*α*σ
      + D*σ^2/2 + g*σ + f = 0 := by
  field_simp
  ring

#print axioms switchFourth
#print axioms quarticTangent
#print axioms cubicMixed
#print axioms orbitCubic
#print axioms commonFourth
#print axioms movement
#print axioms extractedTau

end Filter93.Quartic
end
