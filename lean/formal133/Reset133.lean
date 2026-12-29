import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Filter133.Reset
noncomputable section

def loss (x y s : ℝ) := (max 0 (s*x-y))^2/(1-s^2)
def clipped (a b s : ℝ) := (max 0 (b-s*a))^2/(1-s^2)

theorem variance {s r : ℝ} (hs : 0 ≤ s) (hl : s ≤ r) (hr : r < 1) :
    0 < 1-s^2 := by nlinarith [mul_pos (sub_pos.mpr (hl.trans_lt hr)) (show 0 < 1+s by linarith)]

theorem reserve (x y : ℝ) (hy : 0 ≤ y) : loss x y 0 = 0 := by
  unfold loss
  rw [max_eq_left (by linarith : 0*x-y ≤ 0)]
  simp

theorem reset {x y s : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0) (hs : 0 ≤ s) (hu : s < 1) :
    loss x y 0 = y^2 ∧ y^2 ≤ loss x y s := by
  have h := mul_nonneg hs hx
  unfold loss
  rw [max_eq_right (by linarith : 0 ≤ 0*x-y), max_eq_right (by linarith : 0 ≤ s*x-y)]
  constructor
  · simp
  · apply (le_div_iff₀ (variance hs le_rfl hu)).mpr
    nlinarith [sq_nonneg (y*s)]

theorem negative {x y s : ℝ} : loss x y s = clipped (-x) (-y) s := by
  unfold loss clipped
  rw [show -y-s*(-x) = s*x-y by ring]

theorem complete_square (a b s : ℝ) :
    (b-s*a)^2 = (1-s^2)*(b^2-a^2) + (a-s*b)^2 := by ring

theorem cap_optimal {a b r s : ℝ} (hs : 0 ≤ s)
    (hl : s ≤ r) (hr : r < 1) (hb : b ≤ r*a) :
    clipped a b r = 0 ∧ 0 ≤ clipped a b s := by
  have hv := variance hs hl hr
  unfold clipped
  rw [max_eq_left (sub_nonpos.mpr hb)]
  constructor
  · simp
  · positivity

theorem interior {a b r : ℝ} (ha : 0 ≤ a) (hr : r < 1)
    (hb : r*a < b) (hh : a < r*b) (h0 : 0 ≤ r) :
    0 ≤ a/b ∧ a/b ≤ r ∧ clipped a b (a/b) = b^2-a^2 ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ r → b^2-a^2 ≤ clipped a b s := by
  have hp := (mul_nonneg h0 ha).trans_lt hb
  have hd := div_nonneg ha hp.le
  have hu := ((div_lt_iff₀ hp).mpr hh).le
  refine ⟨hd, hu, ?_, ?_⟩
  · have h := (mul_le_mul_of_nonneg_right hu ha).trans hb.le
    unfold clipped
    rw [max_eq_right (sub_nonneg.mpr h)]
    apply (div_eq_iff (variance hd hu hr).ne').mpr
    rw [complete_square, div_mul_cancel₀ _ hp.ne', sub_self]
    ring
  · intro s hs hu'
    have h := (mul_le_mul_of_nonneg_right hu' ha).trans hb.le
    unfold clipped
    rw [max_eq_right (sub_nonneg.mpr h)]
    apply (le_div_iff₀ (variance hs hu' hr)).mpr
    rw [complete_square]
    linarith [sq_nonneg (a-s*b)]

theorem boundary {a b r s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hl : s ≤ r)
    (hr : r < 1) (hb : r*a < b) (hh : r*b ≤ a) :
    clipped a b r = (b-r*a)^2/(1-r^2) ∧ clipped a b r ≤ clipped a b s := by
  have hr' := hs.trans hl
  have hb' := (mul_nonneg hr' ha).trans hb.le
  have h := (mul_le_mul_of_nonneg_right hl ha).trans hb.le
  unfold clipped
  rw [max_eq_right (sub_nonneg.mpr hb.le), max_eq_right (sub_nonneg.mpr h)]
  refine ⟨rfl, ?_⟩
  apply (div_le_div_iff₀ (variance hr' le_rfl hr) (variance hs hl hr)).mpr
  have hx := mul_le_mul_of_nonneg_right hl hb'
  have h1 := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h)
  have h2 := mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr (hx.trans hh))
  linarith [mul_nonneg (sub_nonneg.mpr hl) (add_nonneg h1 h2)]

#print axioms variance
#print axioms reserve
#print axioms reset
#print axioms negative
#print axioms complete_square
#print axioms cap_optimal
#print axioms interior
#print axioms boundary
end
end Filter133.Reset
