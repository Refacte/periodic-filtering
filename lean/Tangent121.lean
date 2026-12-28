import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Filter121.Tangent
theorem gap (t d x : ℝ) (ht : 0 ≤ t) (hd : 0 ≤ d) (hx : 0 < 1+t*x) :
    (t+d)/(1+t*d)+(1-t^2)/(1+t*d)^2*(x-d)-(t+x)/(1+t*x)
      = t*(1-t^2)*(x-d)^2/((1+t*d)^2*(1+t*x)) := by
  have h : 0 < 1+t*d := by positivity
  field_simp
  ring

theorem support (t d x : ℝ) (ht : 0 ≤ t) (h : t ≤ 1)
    (hd : 0 ≤ d) (hx : 0 < 1+t*x) :
    (t+x)/(1+t*x) ≤ (t+d)/(1+t*d)+(1-t^2)/(1+t*d)^2*(x-d) := by
  rw [← sub_nonneg, gap t d x ht hd hx]
  have he : 0 ≤ 1-t^2 := by nlinarith
  positivity

theorem witness (t d : ℝ) (ht : 0 ≤ t) (h : t < 1) (hd : 0 ≤ d) :
    ((t+d)/(1+t*d)-t)/(1-(t+d)/(1+t*d)*t) = d := by
  have h1 : 0 < 1+t*d := by positivity
  have h2 : 0 < 1-(t+d)/(1+t*d)*t := by
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ h1]
    nlinarith
  rw [div_eq_iff h2.ne']
  field_simp
  ring

#print axioms gap
#print axioms support
#print axioms witness
end Filter121.Tangent
