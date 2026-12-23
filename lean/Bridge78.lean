import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

noncomputable section
namespace Filter78.Bridge
set_option maxHeartbeats 600000

theorem endpoint {u v z s w m : ℝ}
    (h : 2*w=1+u-v) (hc : 2*w*m=1/2-v+z-s) :
    u+1-2*w=v ∧ -z+u+1/2-2*w*(1-m)= -s := by
  constructor <;> nlinarith

theorem widthChange {w b u a v : ℝ} (hw : 2*w=1+u-v)
    (hb : 2*b=1+a-v) : w-b=(u-a)/2 := by linarith

theorem centerChange {w b u a v M m z s : ℝ} (hw : 2*w=1+u-v)
    (hb : 2*b=1+a-v) (hm : 2*w*m=1/2-v+z-s)
    (hM : 2*b*M=1/2-v) :
    2*w*(m-M)=z-s-(u-a)*M := by
  have h : (2*w-2*b)*M=(u-a)*M := by rw [show 2*w-2*b=u-a by linarith]
  nlinarith

theorem shiftCharge {A d z s r δ : ℝ}
    (hA : A=d+z+s) (hs : s=δ/16)
    (hd : d^2+z^2 ≤ 1024*r)
    (hδ : 0 ≤ δ) (hu : δ ≤ 1/16) :
    8*A^2 ≤ 24576*r + δ/128 := by
  rw [hA]
  have h : (d+z+s)^2 ≤ 3*(d^2+z^2+s^2) := by
    nlinarith [sq_nonneg (d-z),sq_nonneg (d-s),sq_nonneg (z-s)]
  nlinarith

theorem shiftedHeight {g v x δ D : ℝ}
    (hh : 0 ≤ x) (hl : x ≤ δ) (hu : δ ≤ 1/16)
    (hd : δ/4 ≤ D) (hv : |v| ≤ 1/1024)
    (hb : |g+δ/16+x*v| ≤ x^2/2) :
    -D ≤ g ∧ g ≤ 0 := by
  obtain ⟨l,r⟩ := abs_le.mp hv
  obtain ⟨p,q⟩ := abs_le.mp hb
  have k := mul_le_mul_of_nonneg_left l hh
  have j := mul_le_mul_of_nonneg_left r hh
  constructor <;> nlinarith

theorem defect {a r m : ℝ} (h : 0 ≤ m) (hm : m ≤ 8*a+10*a)
    (hr : a^2=r) : m^2 ≤ 324*r := by nlinarith

theorem jet {z y t r d : ℝ}
    (hm : t^2 ≤ 324*r) (hz : z^2+y^2 ≤ r)
    (hg : |d| ≤ |z|+|y|+|t|) : d^2+z^2 ≤ 1024*r := by
  have h : (|z|+|y|+|t|)^2 ≤ 3*(z^2+y^2+t^2) := by
    nlinarith [sq_nonneg (|z|-|y|),sq_nonneg (|z|-|t|),sq_nonneg (|t|-|y|),
      sq_abs z, sq_abs y,sq_abs t]
  have j := pow_le_pow_left₀ (abs_nonneg d) hg 2
  rw [sq_abs] at j
  nlinarith

#print axioms endpoint
#print axioms widthChange
#print axioms centerChange
#print axioms shiftCharge
#print axioms shiftedHeight
#print axioms defect
#print axioms jet
end Filter78.Bridge
end
