import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Filter122.Weight
theorem affine (a b c u v : ℝ) (hu : 0 < u) (hv : u ≤ v)
    (h0 : 0 ≤ a) (h1 : c < a+v*b) : c/v < (a+u*b)/u := by
  have hp := hu.trans_le hv
  rw [div_lt_div_iff₀ hp hu]
  linarith [mul_le_mul_of_nonneg_left hv h0, mul_lt_mul_of_pos_right h1 hu]

theorem implicit (a b c x y u : ℝ) (hc : 0 < 1-c)
    (hx : x = a + u*b + c*x) (hy : y = a/(1-c)+u*(b/(1-c))) :
    x = y := by
  rw [hy]
  field_simp
  linarith

theorem slope (f s h : ℕ → ℝ)
    (hp : ∀ j, 0 < h j) (hs : StrictMono s)
    (hd : ∀ j, f (j+1)-f j = h j*s j)
    (k : ℕ) (hl : ∀ j, j+1 = k → f k < f j) (hr : f k < f (k+1)) :
    (∀ j, j < k → f (j+1) < f j) ∧ (∀ j, k ≤ j → f j < f (j+1)) := by
  constructor
  · intro j hj
    cases k with
    | zero => exact (Nat.not_lt_zero j hj).elim
    | succ k =>
      have hn : s k < 0 := by
        by_contra! h
        linarith [mul_nonneg (hp k).le h, hd k, hl k rfl]
      linarith [mul_neg_of_pos_of_neg (hp j) ((hs.monotone (Nat.le_of_lt_succ hj)).trans_lt hn), hd j]
  · intro j hj
    have hm : 0 < s k := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos (hp k).le h, hd k]
    linarith [mul_pos (hp j) (hm.trans_le (hs.monotone hj)), hd j]

#print axioms affine
#print axioms implicit
#print axioms slope
end Filter122.Weight
