import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Filter98.Front98
set_option maxHeartbeats 1600000

theorem simpleContact (A B x d r q c : ℝ) (hx : 0 ≤ x) (ha : 0 < A)
    (hz : A*x/3+B*d+r = 0)
    (h₁ : A*x+B*d+q ≤ -c*d) (h₂ : r-q < c*d) : False := by
  nlinarith

theorem stationarySign (s h l : ℝ)
    (he : h^2+s^2-4-2*s*h*l=0) :
    h^2+s*(2-s)-(2+s)*h*l = (2-s)*(2+2*s-h*l) := by linarith

theorem negativeBranch (s h l lp b : ℝ) (hs : 0 < s) (hs' : s < 2)
    (hh : 0 < h) (hl : l < 1) (hb : b*lp < l)
    (he : h^2+s^2-4-2*s*h*l=0) :
    0 < h^2+s*(2-s)-2*h*l-s*h*b*lp := by
  have h₀ : h < s+2 := by
    have hw := mul_lt_mul_of_pos_left hl (show 0 < s*h by positivity)
    by_contra! bad
    nlinarith
  have h₁ : 0 < 2+2*s-h*l := by nlinarith
  have h₂ : 0 < (2-s)*(2+2*s-h*l) := mul_pos (by linarith) h₁
  rw [← stationarySign s h l he] at h₂
  have := mul_lt_mul_of_pos_left hb (show 0 < s*h by positivity)
  nlinarith

theorem positiveCurvature (v : ℝ) (hv : 0 ≤ v) :
    0 < 2+(2+v)*(2+3*v)/2-(8+4*v)/3 := by nlinarith

theorem varianceGain (b l s : ℝ) (hs : 0 < s) (hb : 1 < b*l) :
    0 < 2*(b*l-1)/s^2 := by
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hb)) (by positivity)

theorem derivativeIdentity (h v l g a : ℝ) (hh : 0 < h) :
    2*h+2*v*(-(2+v)/h)+2*((-(2+v)/h)*h*l+v*l+v*h*g*a) =
    2*h-2*v*(2+v)/h-4*l+2*v*h*a*g := by
  field_simp
  ring

theorem finiteCut (s : Finset ℕ) (p : ℕ → Prop)
    (hp : ∀ i, i ∉ s → p i) (hf : ∀ i ≤ s.sup id, p i) : ∀ i, p i := by
  intro i
  by_cases h : i ∈ s
  · exact hf i (Finset.le_sup (f := id) h)
  · exact hp i h
#print axioms simpleContact
#print axioms stationarySign
#print axioms negativeBranch
#print axioms positiveCurvature
#print axioms varianceGain
#print axioms derivativeIdentity
#print axioms finiteCut

end Filter98.Front98
end
