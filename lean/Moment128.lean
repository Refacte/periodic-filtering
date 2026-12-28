import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Filter128.Moment

theorem moved (a b c : ℝ) (ha : 0 < a) (hb : b < a) (hv : b^2 < a*c) :
    (b-c)/(a-b) < b/a := by
  rw [div_lt_div_iff₀ (sub_pos.mpr hb) ha]
  nlinarith

theorem strict_pass (a b c L : ℝ) (ha : 0 < a) (hL : L < 1) (hb : b ≤ L*a)
    (hv : b^2 < a*c) : 0 < L*(a-b) - (b-c) := by
  have ht : b < a := by nlinarith
  have hp := (moved a b c ha ht hv).trans_le ((div_le_iff₀ ha).mpr hb)
  exact sub_pos.mpr ((div_lt_iff₀ (sub_pos.mpr ht)).mp hp)

theorem edge (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : c^2 < b*d) (he : d = a*c) : c ≠ a*b := by
  intro hh
  rw [hh] at he h
  rw [he] at h
  have _ := mul_pos ha hb
  nlinarith

theorem threshold {V : Type*} (D : V → ℝ) (hD : ∀ v, 0 ≤ D v)
    (v₀ : V) (hz : D v₀ = 0) (L w c A : ℝ) (hl : 0 < L) :
    (∀ x : ℝ, ∀ v, 0 ≤ D v + (c+L*A-w)*x^2) ↔ (w-c)/L ≤ A := by
  rw [div_le_iff₀ hl]
  constructor
  · intro h
    have ht := h 1 v₀
    rw [hz] at ht
    nlinarith
  intro h x v
  exact add_nonneg (hD v) (mul_nonneg (by nlinarith) (sq_nonneg _))

theorem mass_drop (a b c L A B : ℝ) (ha : 0 < a) (hL : L < 1) (hp : 0 < L)
    (hb : b ≤ L*a) (hv : b^2 < a*c) (he : L*(a-b) - (b-c) + L*(B-A) = 0) :
    B < A := by
  have ht := strict_pass a b c L ha hL hb hv
  by_contra! h
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h)]

theorem isolated (N J J' e h : ℝ) (hh : 2*e < h) (hj : h ≤ J'-J)
    (hg : |J-N| ≤ e) : N+e < J' := by linarith [(abs_le.mp hg).1]

#print axioms moved
#print axioms strict_pass
#print axioms edge
#print axioms threshold
#print axioms mass_drop
#print axioms isolated
end Filter128.Moment
