import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Filter128.Location

theorem original (p q : ℝ) (hp : 6.32621 ≤ p ∧ p ≤ 6.32659)
    (he : |q-p| ≤ 1/10^8) : 6.3262 < q ∧ q < 6.3266 := by
  have hx := abs_le.mp he
  constructor <;> linarith

theorem surcharge (k c v D : ℝ) (hr : |D-(k-c)| ≤ (v^2/2+7000*|v|)/10^37+1/10^20)
    (hv : |v| ≤ 10000) : |D-(k-c)| < 1/10^18 := by
  have hs : v^2 ≤ 10000^2 := by nlinarith [sq_abs v,abs_nonneg v]
  linarith

theorem window (k c E d f : ℝ) (hd : d ≥ 0) (hf : f ≤ 0)
    (h1 : k < c - E → d < 0) (h2 : c+E < k-2 → 0 < f) :
    c-E ≤ k ∧ k ≤ c+2+E := by
  constructor
  · by_contra! h
    exact (h1 h).not_ge hd
  by_contra! h
  exact (h2 (by linarith)).not_ge hf

theorem integer_choice (k : ℕ) (c : ℝ) (he : Even k)
    (h1 : 11292565130734167556778052681891166501 + (0.12179:ℝ) < c)
    (h2 : c < 11292565130734167556778052681891166501 + (0.12180:ℝ))
    (hw : c-1/10^18 ≤ (k:ℝ) ∧ (k:ℝ) ≤ c+2+1/10^18) :
    k = 11292565130734167556778052681891166502 := by
  have hlo : 11292565130734167556778052681891166501 < k := by
    have hr : 11292565130734167556778052681891166501 < (k:ℝ) := by linarith
    exact_mod_cast hr
  have hhi : k < 11292565130734167556778052681891166504 := by
    have hr : (k:ℝ) < 11292565130734167556778052681891166504 := by linarith
    exact_mod_cast hr
  obtain ⟨j,hj⟩ := he
  omega

theorem modeled (a b : ℝ) (ha : a < 0.000265) (hb : b ≤ 0.99986^2) : a+b < 1 := by
  linarith

#print axioms original
#print axioms surcharge
#print axioms window
#print axioms integer_choice
#print axioms modeled
end Filter128.Location
