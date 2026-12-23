import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Filter74.Switch
set_option maxHeartbeats 650000

theorem repair {u v s t x : ℝ} (hx : 0 < x) (hst : s < t)
    (hg : v+t*x < u+s*x) :
    t-((v+2*t)-u)/2 = (u-v)/2 ∧ 0 < t-((v+2*t)-u)/2 := by
  constructor
  · ring
  · linarith [mul_lt_mul_of_pos_right hst hx]

theorem charge {a W h p d m : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 923/1000) (hw : 104/100 ≤ W)
    (hh : 0 ≤ h) (hp : h ≤ p) (hm : 0 < m)
    (hd : 35*m*d/96 ≤ p-h) :
    (a^2+4)*h^2/(2*W*m)+d*h/2 ≤ 7*p^2/(3*m) := by
  have hW : 0 < W := by linarith
  have h1 : 3*(a^2+4) ≤ 14*W := by nlinarith
  have h2 : (a^2+4)*h^2/(2*W*m) ≤ 7*h^2/(3*m) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg h)]
  have h3 : 7*h^2/(3*m)+d*h/2 ≤ 7*p^2/(3*m) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hd hh, mul_nonneg (sub_nonneg.mpr hp) hh,
      sq_nonneg (p-h)]
  linarith

theorem matched (t : ℝ) (ht : 0 ≤ t) :
    ((3+t)/2+3/2)/2*((t/(3+t)-t/4)^2+(t/(3+t)+t/4)^2) =
      t*(7/16-9/(3+t)^2+(3+t)^2/16)/2 := by
  have : 0 < 3+t := by linarith
  field_simp
  ring

theorem bridge {x U E m u v : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 7/40)
    (hu : 0 ≤ U) (he : E ≤ 93/100*m) (hm : 0 ≤ m)
    (hv : 53/100*m ≤ v) (hc : u ≤ (1-x)*U+x*E-x*(1-x)*m/2) :
    u ≤ U+x*v := by
  have h1 := mul_le_mul_of_nonneg_left he hx
  have h2 := mul_le_mul_of_nonneg_left hv hx
  have h3 := mul_le_mul_of_nonneg_right hx' (mul_nonneg hx hm)
  nlinarith [mul_nonneg hx hu,mul_nonneg hx hm]

theorem weighted_mass {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2*c)
    (hs : a+b+c ≤ 1) (hd : d ≤ (79/100)^2/2*a+b) :
    d ≤ 2/3 := by linarith

theorem nine {r S e : ℝ} (hr : 0 ≤ r) (hb : r ≤ 1/80)
    (hS : 0 ≤ S) (he : e ≤ 600/79*S)
    (h : ∀ t : ℝ, 0 < t → t ≤ 7/40 →
       2*t*S-t^2*(2/3+400/79*S) ≤ r) :
    e ≤ 9*Real.sqrt r := by
  have hs := Real.sqrt_nonneg r
  have hh := Real.sq_sqrt hr
  have hu : Real.sqrt r ≤ 9/80 := by nlinarith
  rcases hr.eq_or_lt with z|pos
  · rw [← z, Real.sqrt_zero, mul_zero]
    by_cases H : 0 < S
    · let t := S/(1+10*S)
      have hden : 0 < 1+10*S := by linarith
      have ht : 0 < t := by unfold t; positivity
      have hmax : t ≤ 7/40 := by unfold t; rw [div_le_iff₀ hden]; linarith
      have hyp := h t ht hmax
      have hmul : t*(1+10*S)=S := div_mul_cancel₀ _ hden.ne'
      have hc : t*(2/3+400/79*S) < 2*S := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left hc ht]
    · linarith
  have hp := Real.sqrt_pos.mpr pos
  have hw := h (Real.sqrt r) hp (by linarith)
  have hc : 2*S - Real.sqrt r*(2/3+400/79*S) ≤ Real.sqrt r := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hu hS]

end Filter74.Switch
#print axioms Filter74.Switch.repair
#print axioms Filter74.Switch.charge
#print axioms Filter74.Switch.matched
#print axioms Filter74.Switch.bridge
#print axioms Filter74.Switch.weighted_mass
#print axioms Filter74.Switch.nine
