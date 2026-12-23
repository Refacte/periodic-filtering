import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter79.Spacing
set_option maxHeartbeats 600000

theorem hat {V m : ℝ} (h : 5*m/2 < V) :
    m < (1-2*(3/10))*V ∧ (1:ℝ)/2 < 2*(3/10)-(3/10)^2 := by
  constructor <;> linarith

theorem depth {g v a y z : ℝ} (ha : a ≤ 1/16) (hy : 0 ≤ y)
    (hb : y ≤ 1/12) (hv : -(1:ℝ)/3 ≤ v)
    (hg : g+v+1/2 ≤ a/2) (hz : z ≤ g-y*v+y^2/2) : z ≤ -1/16 := by
  nlinarith

theorem falling {v w : ℝ} (hv : v < -(1:ℝ)/3)
    (hw : w ≤ v+1/12) : w ≤ -1/4 := by linarith

theorem hinge {B a m P Q L : ℝ} (ha : 0 < a) (hq : Q ≤ m)
    (hp : a*m=P/16) (hl : L < a*Q/2) (hb : B ≤ 4*L+6*m*a) :
    B < P/2 := by nlinarith

theorem chord {p H t a : ℝ} (ha : a ≤ 1/16)
    (ht : t ≤ H-a) (hd : t-p ≤ 1)
    (hs : p < H-1 → t ≤ H-1) : a ≤ (H+1-p)/2-(t-p) := by
  rcases lt_or_ge p (H-1) with h|h
  · linarith [hs h]
  · linarith

theorem interpolate {P Q a t : ℝ} (hp : Q ≤ P) (hq : 0 ≤ Q)
    (ha : a ≤ 1/16) (ht : t ≤ 1) :
    a*Q/2 ≤ Q*(a*t)/2+P*(1-t)/4 := by
  have b : 0 ≤ P-2*Q*a := by nlinarith
  nlinarith [mul_nonneg b (sub_nonneg.mpr ht)]

#print axioms hat
#print axioms depth
#print axioms falling
#print axioms hinge
#print axioms chord
#print axioms interpolate
end Filter79.Spacing
end
