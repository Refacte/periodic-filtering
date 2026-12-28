import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Filter125.Envelope

theorem adverse (z a h p c q w t : ℝ)
    (hs : z = h + c*p*q) (ha : -t ≤ h)
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : -w ≤ q) (hw : 0 ≤ w)
    (gap : t + c*w < a) : 0 < a + z := by
  have h : -w ≤ p*q := by nlinarith [mul_le_mul_of_nonneg_left hq hp,
      mul_le_mul_of_nonneg_right hp' hw]
  linarith [mul_le_mul_of_nonneg_left h hc]

theorem real_schur (c t g : ℝ)
    (hc : 0 ≤ c) (hc' : c < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : -1 ≤ g) (hu : g ≤ 1) :
    t*g ≤ (c+t*g)/(1+c*t*g) := by
  have h1 : -1 ≤ t*g := by nlinarith
  have h2 : t*g ≤ 1 := by nlinarith
  have h3 : 0 < 1+c*t*g := by nlinarith [mul_le_mul_of_nonneg_left h1 hc]
  rw [le_div_iff₀ h3]
  nlinarith [mul_nonneg hc (mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 1+t*g by linarith))]

theorem induction_bound (a : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (h₀ : -1 ≤ a 0) (step : ∀ i, x * a i ≤ a (i+1)) :
    ∀ d : ℕ, -(x^d) ≤ a d := by
  intro d
  induction d with
  | zero => simpa using h₀
  | succ n ih =>
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hx,step n]

theorem price (E W : ℝ) (he : E ≤ 1) (hw : W ≤ 2.73) :
    1482*E+598*W < 3117 := by linarith

#print axioms adverse
#print axioms real_schur
#print axioms induction_bound
#print axioms price
end Filter125.Envelope
