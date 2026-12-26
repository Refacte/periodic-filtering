import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Filter98.Center98
set_option maxHeartbeats 1600000

theorem propagation (a b c t x y : ℝ) (hc : 0 ≤ c) (hc' : c ≤ b)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hz : a*t ≤ x) (he : y = b*x) :
    c*t*a ≤ y := by
  rw [he, mul_assoc, mul_comm t a]
  exact (mul_le_mul_of_nonneg_left hz hc).trans
    (mul_le_mul_of_nonneg_right hc' (le_trans (mul_nonneg ha ht) hz))

theorem geometric (a : ℕ → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (h : ∀ n, k*a (n+1) ≤ a (n+2)) (n : ℕ) :
    k^n*a 1 ≤ a (n+1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hk).trans (h m)

theorem boundaryTransfer (a h x q : ℝ) (ha : 38/100 < a)
    (hh : h < 7/100) (hx : x < 5/100000 + 1/1000000000)
    (hcost : a-h-320*x ≤ q) : 29/100 < q := by linarith

theorem chordDeterminant (b u l w h v f : ℝ)
    (hb : b = v*h) (hl : l = 4*v) (hu : u = v*(2+w)) :
    b^2+(u-l)*b*f-u*(l-u-b*f) =
      v^2*(h^2+w^2-4+2*w*h*f) := by
  rw [hb, hl, hu]
  ring

theorem centeredLoss (a : ℝ) (ha : 0 ≤ a) (h : 154/100*a + 27/100*a^2 ≤ 3) :
    a < 8/5 := by
  by_contra! he
  nlinarith

theorem positiveHeight (a t chi : ℝ) (hc : 0 ≤ chi) (ha : a < 8/5)
    (ht : t ≤ 107/100*a) : 0 < 2+chi-t := by linarith

theorem foldDerivative (h w v f g : ℝ) (hh : 1 ≤ h)
    (hw : -2 ≤ w) (hW : w ≤ 1/16)
    (hv : 0 ≤ v) (hV : v ≤ 1/16) (hf : f ≤ v*h) (hg : 0 ≤ g) (hG : g ≤ 1) :
    0 < 2*h-2*w*(2+w)/h-4*f+2*w*h*v*g := by
  have h₁ : w*(2+w) ≤ 1/16*(2+1/16) := by nlinarith
  have h₂ : 2*w*(2+w)/h ≤ 1/3 := by
    apply (div_le_iff₀ (by linarith : 0 < h)).2
    linarith
  have h₃ : 0 ≤ h*v*g := by
    have : 0 ≤ h := by linarith
    positivity
  have h₄ : h*v*g ≤ h/16 := by
    have : 0 ≤ h*v := by nlinarith
    nlinarith
  have h₅ := mul_le_mul_of_nonneg_right hw h₃
  nlinarith
#print axioms propagation
#print axioms geometric
#print axioms boundaryTransfer
#print axioms chordDeterminant
#print axioms centeredLoss
#print axioms positiveHeight
#print axioms foldDerivative

end Filter98.Center98
end
