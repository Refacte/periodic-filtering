import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Filter96.Bilateral96
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem adjointNorm (C D : E → E)
    (had : ∀ x y, ⟪C x, y⟫ = ⟪x, D y⟫)
    (hcomm : ∀ x, D (C x) = C (D x)) (x : E) :
    ‖C x‖ ^ 2 = ‖D x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, had, hcomm,
    ← had, real_inner_comm]

theorem allpass (C D V : E → E)
    (had : ∀ x y, ⟪C x, y⟫ = ⟪x, D y⟫)
    (hcomm : ∀ x, D (C x) = C (D x))
    (hv : ∀ x, D (V x) = x) (x : E) :
    ‖C (V x)‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [adjointNorm C D had hcomm, hv]

theorem distanceIdentity (x y : E) (h : ⟪x, y⟫ = 0) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq_real, h]
  ring

theorem optimum (C D V : E → E)
    (had : ∀ x y, ⟪C x, y⟫ = ⟪x, D y⟫)
    (hcomm : ∀ x, D (C x) = C (D x))
    (hv : ∀ x, D (V x) = x)
    (hvc : ∀ a, V (C a) = C (V a))
    (hleft : ∀ a, V (D a) = a)
    (x : E) (neg : E → Prop)
    (horth : ∀ w, neg w → ⟪x, w⟫ = 0)
    (hstable : ∀ w, neg w → neg (V w))
    (y : E) (h : neg (C y - D x))
    (hsub : ∀ a b, V (a-b) = V a - V b) :
    ‖y‖^2 = ‖x‖^2 + ‖V (C y - D x)‖^2 := by
  have ht := distanceIdentity x (V (C y - D x)) (horth _ (hstable _ h))
  rw [← ht, hsub, show V (D x) = x from by
    exact (show ∀ a, V (D a) = a from hleft) x, add_sub_cancel]
  rw [hvc, allpass C D V had hcomm hv]

#print axioms adjointNorm
#print axioms allpass
#print axioms distanceIdentity
#print axioms optimum

end Filter96.Bilateral96
end
