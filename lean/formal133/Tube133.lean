import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Filter133.Tube

-- Division by the wall at the current site gives this scalar estimate.
theorem slack {j u g : ℝ} (hj : 0 < j) (hu : 0 ≤ u)
    (hc : g*j ≤ u*(j-g)) : 1/(1+u/j) ≤ 1-g/j := by
  have hd : 0 < 1+u/j := by positivity
  apply (div_le_iff₀ hd).mpr
  field_simp
  linarith

theorem wall {x y a b w v : ℝ} (ha : 0 ≤ a)
    (h : x ≤ a*y+b) (hy : y ≤ v) (hw : a*v+b ≤ w) : x ≤ w :=
  h.trans ((add_le_add (mul_le_mul_of_nonneg_left hy ha) (le_refl b)).trans hw)

theorem backward (x a b w : ℕ → ℝ) (m n : ℕ)
    (ha : ∀ i, m ≤ i → i < m+n → 0 ≤ a i)
    (h : ∀ i, m ≤ i → i < m+n → x i ≤ a i * x (i+1) + b i)
    (hw : ∀ i, m ≤ i → i < m+n → a i*w (i+1)+b i ≤ w i)
    (ht : x (m+n) ≤ w (m+n)) : x m ≤ w m := by
  induction n generalizing m with
  | zero => simpa using ht
  | succ n ih =>
    apply wall (ha m le_rfl (by omega)) (h m le_rfl (by omega)) _ (hw m le_rfl (by omega))
    apply ih (m+1)
    · intro i l u; exact ha i (by omega) (by omega)
    · intro i l u; exact h i (by omega) (by omega)
    · intro i l u; exact hw i (by omega) (by omega)
    · rwa [show m+1+n = m+n.succ by omega]

theorem fixed_comparison {g e t : ℝ} (hg : g < 1) (hh : t ≤ e+g*t) :
    t ≤ e/(1-g) := by
  apply (le_div_iff₀ (sub_pos.mpr hg)).mpr
  linarith

theorem response {g d t x G : ℝ} (hg : g ≤ 1/10^6)
    (ht : 0 ≤ t) (hc : t ≤ d+g*t) (hG : 0 ≤ G) (hx : x ≤ G*t) :
    x ≤ G*(1001/1000*d) := by
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ hG
  linarith [mul_le_mul_of_nonneg_right hg ht]

-- Two consecutive losses can be grouped, provided the skipped sign is supplied.
theorem grouped (z₀ z₁ z₂ r s : ℝ) :
    (z₂ - s*z₁) + s*(z₁ - r*z₀) = z₂ - (s*r)*z₀ := by ring

theorem two_losses {a b s r u v : ℝ} (hs : 0 ≤ s)
    (hu : a ≤ u) (hv : b ≤ v) (h : 0 ≤ b+s*a)
    (h₁ : 0 < 1-r^2) (h₂ : 0 < 1-s^2) :
    (b+s*a)^2 ≤ (1-(s*r)^2)*(u^2/(1-r^2)+v^2/(1-s^2)) := by
  have hm : b+s*a ≤ v+s*u := add_le_add hv (mul_le_mul_of_nonneg_left hu hs)
  have hh : (b+s*a)^2 ≤ (v+s*u)^2 := by nlinarith
  refine hh.trans ?_
  field_simp
  nlinarith [sq_nonneg ((1-s^2)*u-s*(1-r^2)*v)]

#print axioms slack
#print axioms wall
#print axioms backward
#print axioms fixed_comparison
#print axioms response
#print axioms grouped
#print axioms two_losses
end Filter133.Tube
