import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter89.Join89
set_option maxHeartbeats 1200000


theorem firstRight (l d u z : ℝ) :
    let v := l+1/2
    let m := u*(2*l+d*u)-z*(2*v+d*z)
    1/2-((v+d*z)^2-(l+d*u)^2) = 1/4-l+d*m := by
  intro v m
  unfold m v
  ring

theorem widthRight (l d u z : ℝ) :
    let v := l+1/2
    (u-z)*(l+v+d*(u+z))-(u+z)/2 = u*(2*l+d*u)-z*(2*v+d*z) := by
  intro v
  unfold v
  ring

theorem sumToBoundary (n : ℕ) (r : ℝ) (x L U : ℕ → ℝ)
    (h : ∀ i, U i + L (i+1) = 0) :
    ∑ i ∈ Finset.range (n+1), r^i*(x i*L i + r*x (i+1)*U i) =
    x 0*L 0 + r^(n+1)*x (n+1)*U n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ r (n+1)]
    linear_combination r^(n+1)*x (n+1) * (h n)

theorem rankOne {a b c d v : ℝ} (hc : c=v*a) (hd : d=v*b) :
    a*d-b*c=0 := by rw [hc,hd];ring

theorem signAdd {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≤ c) (k : d ≤ b) :
    |a*d-b*c| = a*|d-b| + b*|c-a| := by
  have t : a*d-b*c ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_left k ha, mul_le_mul_of_nonneg_left h hb]
  rw [abs_of_nonpos t, abs_of_nonpos (sub_nonpos.mpr k), abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem detChange (a b c d u v w z : ℝ) :
    (a+u)*(d+z)-(b+v)*(c+w)-(a*d-b*c) =
    u*(d+z)+a*z-v*(c+w)-b*w := by ring

theorem detBound {a b c d u v w z M ε : ℝ}
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c+w| ≤ M) (hd : |d+z| ≤ M)
    (hu : |u| ≤ ε) (hv : |v| ≤ ε) (hw : |w| ≤ ε) (hz : |z| ≤ ε)
    (t : (a+u)*(d+z)-(b+v)*(c+w) = 0) :
    |a*d-b*c| ≤ 4*M*ε := by
  have he := le_trans (abs_nonneg u) hu
  have hm := le_trans (abs_nonneg a) ha
  have p := detChange a b c d u v w z
  rw [t,zero_sub] at p
  have m1 : |u*(d+z)| ≤ ε*M := by
    rw [abs_mul]; exact mul_le_mul hu hd (abs_nonneg _) he
  have m2 : |a*z| ≤ M*ε := by
    rw [abs_mul]; exact mul_le_mul ha hz (abs_nonneg _) hm
  have m3 : |v*(c+w)| ≤ ε*M := by
    rw [abs_mul]; exact mul_le_mul hv hc (abs_nonneg _) he
  have m4 : |b*w| ≤ M*ε := by
    rw [abs_mul]; exact mul_le_mul hb hw (abs_nonneg _) hm
  rw [abs_le] at m1 m2 m3 m4 ⊢
  constructor <;> linarith only [m1,m2,m3,m4,p]

#print axioms firstRight
#print axioms widthRight
#print axioms sumToBoundary
#print axioms rankOne
#print axioms signAdd
#print axioms detChange
#print axioms detBound

end Filter89.Join89
end
