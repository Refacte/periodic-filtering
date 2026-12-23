import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
/- Scalar estimates used in the endpoint proof. -/
namespace Filter75.Terminal

theorem min_slope {s D v c : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    (h : -D ≤ -c - s*v + s^2/2) : v ≤ s/2 + D/s := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hs]
  nlinarith

theorem contact {x s D l : ℝ} (hx : 0 < x) (hs : 0 < s)
    (hD : 0 ≤ D) (h : l ≤ x/2+D/x) (h' : l = s/2+D/s) (hxs : x ≤ s) :
    -D ≤ -l*x+x^2/2 ∧ -l*x+x^2/2 ≤ 0 ∧ -l*s+s^2/2 = -D := by
  have hh : s/2 ≤ l := by rw [h']; exact le_add_of_nonneg_right (div_nonneg hD hs.le)
  rw [← sub_le_iff_le_add', le_div_iff₀ hx] at h
  rw [← sub_eq_iff_eq_add', eq_div_iff hs.ne'] at h'
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · nlinarith [mul_nonneg (by linarith : 0 ≤ l-x/2) hx.le]
  · nlinarith

theorem adjacent {s t D : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : s/2+D/s ≤ t/2+D/t) :
    (t-s)*(s*t/2-D) ≥ 0 := by
  field_simp at h
  nlinarith

theorem right {s t D : ℝ} (hs : 0 < s) (ht : s < t)
    (h : (t-s)*(s*t/2-D) ≥ 0) : -(t-s) ≤ 2*(s-(s/2+D/s)) := by
  have h' : 0 ≤ s*t/2-D := nonneg_of_mul_nonneg_right h (sub_pos.mpr ht)
  field_simp
  nlinarith

theorem left {s t D : ℝ} (hs : 0 < s) (ht : t < s)
    (h : (t-s)*(s*t/2-D) ≥ 0) : 2*(s-(s/2+D/s)) ≤ s-t := by
  have h' : 0 ≤ D-s*t/2 := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ht)
    nlinarith
  field_simp
  nlinarith

theorem brake {D r : ℝ} (hD : 1/2 ≤ D) (hr : |r| ≤ 1) :
    -D ≤ -D+r^2/2 ∧ -D+r^2/2 ≤ 0 := by
  obtain ⟨a,b⟩ := abs_le.mp hr
  constructor <;> nlinarith

theorem gap {v d : ℝ} (ha : -(1/2) ≤ v) (hb : v ≤ 1/2)
    (hd : 0 ≤ d) (hu : d ≤ 1/2) (h : d = 0 ∨ 0 ≤ v) :
    v-1+v^2/4 ≤ d ∧ d ≤ v+1-v^2/4 := by
  have hv : v^2 ≤ 1/4 := by nlinarith
  rcases h with h|h <;> constructor <;> linarith

theorem patch {H s D : ℝ} (h : s+8+2*Real.sqrt D ≤ H)
    (e : ℝ) (he : H-(s+8+2*Real.sqrt D) ≤ e)
    (he' : e ≤ H-(s+8+2*Real.sqrt D)+3) :
    0 ≤ e ∧ e+2+2*Real.sqrt D ≤ H-s-3 := by constructor <;> linarith

theorem second_order {T P a E N W D : ℝ}
    (hl : T + a*P - N/2 - (D+1)*(W-N) ≤ E)
    (hu : E ≤ T + a*P) :
    |E-(T+a*P)| ≤ N/2+(D+1)*(W-N) := by
  rw [abs_le]
  constructor <;> linarith

theorem at_tap {c I : ℝ} (hI : 0 ≤ I)
    (h : 4*c+3*I ≥ 3 ∨ (5/2)*c+3*I ≥ 3/2) :
    3/5 ≤ c + (6/5)*I := by
  rcases h with h|h <;> linarith

theorem no_tap {b D I : ℝ} (hb : 6 ≤ b) (h : 16*D ≤ b^2)
    (hI : b^2/8-b*I/4 ≤ D) : 3/5 ≤ (6/5)*I := by
  have h' : b/4 ≤ I := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < b)
    nlinarith
  linarith

#print axioms min_slope
#print axioms contact
#print axioms adjacent
#print axioms right
#print axioms left
#print axioms brake
#print axioms gap
#print axioms patch
#print axioms second_order
#print axioms at_tap
#print axioms no_tap
end Filter75.Terminal
