import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Filter98.Margin98
set_option maxHeartbeats 1600000

theorem twoMargins (Q e A G a t b : ℝ)
    (ha : Q*a=t+A) (ht : e*t=a+G) :
    (Q*e-1)*(t-b*a) = (Q-b)*G+(1-b*e)*A := by
  rw [show G = e*t-a by linarith, show A = Q*a-t by linarith]
  ring

theorem squeeze (a t L U D : ℝ) (hL : 0 < L) (hU : L < U) (hD : 0 < D)
    (hl : 0 < D*(t-L*a)) (hu : D*(t-U*a) < 0) :
    0 < a ∧ 0 < t ∧ L*a < t ∧ t < U*a := by
  have h₁ := pos_of_mul_pos_right hl hD.le
  have h₂ : t-U*a < 0 := by
    by_contra! h
    exact (mul_nonneg hD.le h).not_gt hu
  have h₃ : 0 < a := by
    by_contra! h
    nlinarith
  exact ⟨h₃,by nlinarith,by linarith,by linarith⟩

theorem charge (x y r w : ℝ) (hr : 0 ≤ r) (hw : r ≤ w)
    (hx : 0 < x) (h : 0 < x+w*y) : 0 < x+r*y := by
  rcases le_total 0 y with hy|hy <;> nlinarith

theorem combine (p q w y m : ℝ) (hq : 0 < q) (hw : 0 < w)
    (hy : w*y ≤ m) (hp : m*q ≤ p*w) : y*q ≤ p := by
  apply le_of_mul_le_mul_left _ hw
  nlinarith

theorem volumeLoss (k m j : ℕ) (hk : k = 2*m) (hm : 2 ≤ m) :
    j*m*m ≤ 2*j*(k-m)*(k-m-1) := by
  have h : k-m=m := by omega
  rw [h]
  have h' : m ≤ 2*(m-1) := by omega
  nlinarith [Nat.mul_le_mul_left (j*m) h']

theorem divideCorrection (a b p q h : ℝ) (hh : h = 1+a+p) (hne : h ≠ 0) :
    (1+b+q)/h-(1+b-a) = (q-p-(b-a)*(a+p))/h := by
  field_simp
  rw [hh]
  ring

theorem twoCorrections (r mu z a : ℝ) :
    2*r*(mu+2/(1-z))*a-2*r/(1-z)*a =
    2*r*(mu+1/(1-z))*a := by ring
#print axioms twoMargins
#print axioms squeeze
#print axioms charge
#print axioms combine
#print axioms volumeLoss
#print axioms divideCorrection
#print axioms twoCorrections

end Filter98.Margin98
end
