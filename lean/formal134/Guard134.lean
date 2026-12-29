import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Filter134.Guard

theorem size {a p : ℂ} {A P : ℝ} (h₁ : ‖a - p‖ ≤ A) (h₂ : ‖p‖ ≤ P) :
    ‖a‖ ≤ A + P := by
  have h := norm_add_le (a-p) p
  rw [sub_add_cancel] at h
  exact le_trans h (add_le_add h₁ h₂)

theorem change {a b p q : ℂ} :
    ‖a*b-p*q‖ ≤ ‖a-p‖*‖q‖ + ‖a‖*‖b-q‖ := by
  rw [show a*b-p*q = (a-p)*q + a*(b-q) by ring]
  exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])

theorem determinant {a b c d p u v : ℂ}
    (h₀ : 209/100 ≤ ‖p*v+u‖)
    (hp : ‖p‖ ≤ 275/100) (hu : ‖u‖ ≤ 67/100) (hv : ‖v‖ ≤ 103/100)
    (ha : ‖a-p‖ ≤ 8/100) (hb : ‖b-(-1)‖ ≤ 8/100)
    (hc : ‖c-u‖ ≤ 32/100) (hd : ‖d-v‖ ≤ 44/100) :
    36/100 ≤ ‖a*d-b*c‖ := by
  have ha' := size ha hp
  have hb' := size hb (show ‖(-1:ℂ)‖ ≤ (1:ℝ) by simp)
  have t₁ := (change (a := a) (b := d) (p := p) (q := v)).trans
    (add_le_add (mul_le_mul ha hv (norm_nonneg _) (by norm_num))
      (mul_le_mul ha' hd (norm_nonneg _) (by norm_num)))
  have t₂ := (change (a := b) (b := c) (p := -1) (q := u)).trans
    (add_le_add (mul_le_mul hb hu (norm_nonneg _) (by norm_num))
      (mul_le_mul hb' hc (norm_nonneg _) (by norm_num)))
  have t := (norm_sub_le (a*d-p*v) (b*c-(-1)*u)).trans (add_le_add t₁ t₂)
  rw [show (a*d-p*v)-(b*c-(-1)*u) = (a*d-b*c)-(p*v+u) by ring] at t
  have z := norm_sub_le (a*d-b*c) ((a*d-b*c)-(p*v+u))
  rw [sub_sub_cancel] at z
  linarith

theorem coefficient {m x a b r s : ℂ} {q : ℝ}
    (h : m*x = a*r-b*s) (hm : 36/100 ≤ ‖m‖) (hab : ‖a‖+‖b‖ ≤ 382/100)
    (hr : ‖r‖ ≤ q) (hs : ‖s‖ ≤ q) :
    ‖x‖ ≤ 11*q := by
  have hq := le_trans (norm_nonneg r) hr
  have t := norm_sub_le (a*r) (b*s)
  rw [← h,norm_mul,norm_mul,norm_mul] at t
  have z := t.trans (add_le_add (mul_le_mul_of_nonneg_left hr (norm_nonneg a))
    (mul_le_mul_of_nonneg_left hs (norm_nonneg b)))
  rw [← add_mul] at z
  have c := (mul_le_mul_of_nonneg_right hm (norm_nonneg x)).trans
    (z.trans (mul_le_mul_of_nonneg_right hab hq))
  linarith

theorem inverse {a b c d p u v x y : ℂ} {q : ℝ}
    (h₀ : 209/100 ≤ ‖p*v+u‖)
    (hp : ‖p‖ ≤ 275/100) (hu : ‖u‖ ≤ 67/100) (hv : ‖v‖ ≤ 103/100)
    (ha : ‖a-p‖ ≤ 8/100) (hb : ‖b-(-1)‖ ≤ 8/100)
    (hc : ‖c-u‖ ≤ 32/100) (hd : ‖d-v‖ ≤ 44/100)
    (hr : ‖a*x+b*y‖ ≤ q) (hs : ‖c*x+d*y‖ ≤ q) :
    ‖x‖ ≤ 11*q ∧ ‖y‖ ≤ 11*q := by
  have h := determinant h₀ hp hu hv ha hb hc hd
  have h₁ : ‖d‖+‖b‖ ≤ 382/100 := by
    linarith [size hd hv, size hb (show ‖(-1:ℂ)‖ ≤ (1:ℝ) by simp)]
  have h₂ : ‖a‖+‖c‖ ≤ 382/100 := by linarith [size ha hp, size hc hu]
  exact ⟨coefficient (by ring) h h₁ hr hs, coefficient (by ring) h h₂ hs hr⟩

#print axioms size
#print axioms change
#print axioms determinant
#print axioms coefficient
#print axioms inverse
end Filter134.Guard
