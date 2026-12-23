import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Filter79.Residual
set_option maxHeartbeats 600000

theorem boundary (b : ℝ) :
    (2*b-b^2-1/2)+1-2*b=1/2-b^2 ∧
    (2*b-b^2-1/2)+1/2-2*b+b^2=0 := by constructor <;> ring

theorem telescope (m d g u M D h v a b r : ℝ)
    (hl : a = m*g+d*u-M*h-D*v+b) :
    a+M*h+(D+r)*v=m*g+d*u+b+r*v := by linarith

theorem signedCharge {p d v u z : ℝ} (hp : 0 ≤ p) (hz : z ≤ 0)
    (hv : |v| ≤ 5/8) :
    p*z+d*(v-u) ≤ |d| *(5/8+|u|) := by
  have h : |v-u| ≤ 5/8+|u| := (abs_sub v u).trans (add_le_add_left hv _)
  have q := mul_le_mul_of_nonneg_left h (abs_nonneg d)
  rw [← abs_mul] at q
  linarith [(le_abs_self (d*(v-u))).trans q,mul_nonpos_of_nonneg_of_nonpos hp hz]

theorem tailGap (T L v u b y : ℝ) :
    (T*(1-b*(1-L*u))+T*L*(1-b)*v) - (T*L*v+T*(1-b*y)) =
    T*b*(y-1-L*(v-u)) := by ring

theorem weighted {n m u v w x : ℝ} (hw : (n+m)*w=n*u+m*v) :
    n*(x-u)^2+m*(x-v)^2 =
    n*(w-u)^2+m*(w-v)^2+(n+m)*(x-w)^2 := by
  linear_combination (2*x-2*w)*hw

theorem loss {r a b c d x y : ℝ}
    (h : r ≤ a+b+c) (hm : b-d ≤ x) (hs : y ≤ a+d) :
    r-(a+d) ≤ c+x ∧ y ≤ a+d := by constructor <;> linarith

theorem enclose {r w s a b q t : ℝ}
    (hm : w-s ≤ r) (hu : r ≤ w+q+t)
    (hl : a ≤ w) (hh : w ≤ b) :
    a-s ≤ r ∧ r ≤ b+q+t ∧ (b+q+t)-(a-s)=b-a+s+q+t := by
  exact ⟨by linarith, by linarith, by ring⟩

#print axioms boundary
#print axioms telescope
#print axioms signedCharge
#print axioms tailGap
#print axioms weighted
#print axioms loss
#print axioms enclose
end Filter79.Residual
end
