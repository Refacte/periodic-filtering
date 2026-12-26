import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Filter99.Volterra99
set_option maxHeartbeats 1600000

theorem parityIndex (n i : ℕ) (hi : i ≤ n) :
    (n-i)%2 = if n%2 = i%2 then 0 else 1 := by
  split <;> omega

theorem signedCubic (a b : ℝ) :
    a^3-b^3=(a-b)*a^2+b*(a-b)*a+b^2*(a-b) := by ring

theorem linearResidual (A B K F G H D E : ℝ) (hu : A=D*F+G)
    (hk : K=E*F^2+H) :
    A*K+B*F=D*E*F^3+D*F*H+G*K+B*F := by
  rw [hu,hk]
  ring

theorem ternaryGain (w u p : ℝ) (hw : 2*w*u^2=1) (hp : 1 < p) :
    3*w*u^2/(p+1/2) < 1 := by
  rw [div_lt_iff₀ (by linarith : 0 < p+1/2)]
  linarith

theorem collapse (p g d m : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (h : m ≤ p + d*m) (h' : p ≤ g*p+d*m)
    (hg : 0 ≤ g) (hd : 0 ≤ d) (he : g+2*d < 1) : m=0 := by
  by_contra h0
  have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm h0)
  have hh : p ≤ m ∨ m < p := le_or_gt p m
  rcases hh with h₁|h₁ <;> nlinarith

theorem doubling (i j n m : ℕ) (h : i+j ≤ n) (hn : n ≤ 2*m) :
    i ≤ m ∨ j ≤ m := by omega

#print axioms parityIndex
#print axioms signedCubic
#print axioms linearResidual
#print axioms ternaryGain
#print axioms collapse
#print axioms doubling

end Filter99.Volterra99
end
