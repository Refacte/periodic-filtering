import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace Filter76.Window
noncomputable section
set_option maxHeartbeats 600000

theorem parabola {s D v : ℝ} (hs : 0 < s)
    (he : -v*s+s^2/2 = -D) :
    v = s/2+D/s := by
  field_simp
  linarith

theorem forbidden {D b u v : ℝ} (hD : 1 < D) (hb : -(1/2) ≤ b)
    (he : v^2=u^2+2*(b+D)) (hv : |v| ≤ 1) : False := by
  obtain ⟨l,r⟩ := abs_le.mp hv
  nlinarith

theorem contactReturn {h w d : ℝ} (hw : -1 ≤ w)
    (h₂ : h ≤ 3)
    (hc : 3*w+9/2-(3-h)^2 ≤ 0) (e : d ≤ h) : d < 2 := by
  by_contra! he
  nlinarith

theorem qBound {q l w d : ℝ} (hw : -1 ≤ w) (hd : 0 ≤ d)
    (hu : d ≤ 2) (hl : 0 ≤ l)
    (h : q^2=l^2/2-(w+2*d)*l+d^2) :
    2*q^2 ≤ (l+3)^2 := by
  nlinarith [mul_nonneg hl (show 0 ≤ 1+w+2*d by linarith)]

theorem window {l d r q x : ℝ} (hs : x^2 = 2)
    (hl : 0 ≤ l) (h : 2*q^2 ≤ (l+3)^2)
    (hr : r ≤ l+3) (hd : l+100 ≤ d) :
    max r (x*q) + 90 ≤ d := by
  have hp : x*q ≤ l+3 := by
    have hg : (x*q)^2 = 2*q^2 := by rw [mul_pow, hs]
    by_contra! hc
    nlinarith
  rcases le_total r (x*q) with a|a
  · rw [max_eq_right a]; linarith
  · rw [max_eq_left a]; linarith

theorem scalarTest {E F J P a b u v e : ℝ}
    (he : 0 < e) (hp : 128*e ≤ P)
    (h₁ : a ≤ J) (h₂ : J ≤ b) (h₃ : b-a ≤ e)
    (h₄ : u ≤ P) (h₅ : P ≤ v) (h₆ : v-u ≤ e)
    (hu : E ≤ J+2/5*P+2*e) (hl : J+24/25*P-2*e ≤ F) :
    E ≤ b+2/5*v+2*e ∧ b+2/5*v+2*e < a+24/25*u-2*e ∧
      a+24/25*u-2*e ≤ F := by
  constructor
  · linarith
  constructor <;> linarith

theorem compression {E F x y u v a b P e : ℝ}
    (he : 0 < e) (hp : 128*e ≤ P)
    (hx : a ≤ x) (hy : x ≤ b) (hw : b-a ≤ 2*e)
    (hu : u ≤ y) (hv : y ≤ v) (ht : v-u ≤ e)
    (h₁ : E ≤ x-y) (h₂ : x-y ≤ E+2*e) (h₃ : E+3/5*P ≤ F) :
    E ≤ b-u ∧ b-u < a-v-2*e+3/5*P ∧ a-v-2*e+3/5*P ≤ F := by
  constructor
  · linarith
  constructor <;> linarith

theorem floorScore {x z a b : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hu : z ≤ 3)
    (ha : a ≤ 1.415*1.162*x)
    (hb : b ≤ 0.05*1.415*1.285*x) :
    0.96*x ≤ (6*(1-0.708)+1.414*z)*x-z*a-b := by
  nlinarith [mul_le_mul_of_nonneg_right ha hz, mul_le_mul_of_nonneg_right hu hx]

#print axioms parabola
#print axioms forbidden
#print axioms contactReturn
#print axioms qBound
#print axioms window
#print axioms scalarTest
#print axioms compression
#print axioms floorScore
end
end Filter76.Window
