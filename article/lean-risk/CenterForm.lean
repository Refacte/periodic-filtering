import SpanCharge

namespace Periodic.CenterForm
noncomputable section
set_option maxHeartbeats 2400000

/-- Twice the displacement of the centers is d. -/
def lower (h k d : ℝ) := k*d^2/4 + (k-h)^2*(k+2*h)/12

/-- Length of the symmetric difference, including zero-width intervals. -/
def moved (l r a b : ℝ) := (r-l)+(b-a)-2*max 0 (min r b - max l a)

theorem movement {l r a b : ℝ} (p : l ≤ r) (q : a ≤ b) :
    0 ≤ moved l r a b ∧ moved l r a b ≤ (r-l)+(b-a) ∧
      (moved l r a b ≤ |(b-a)-(r-l)| ∨ moved l r a b ≤ |(a+b)-(l+r)|) := by
  unfold moved
  refine ⟨?_,by linarith only [le_max_left (0:ℝ) (min r b - max l a)],?_⟩
  · apply sub_nonneg.mpr
    rw [mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 2 by norm_num)]
    exact max_le (by linarith) (by linarith only [min_le_left r b,min_le_right r b,le_max_left l a,le_max_right l a])
  · have v := le_max_right (0:ℝ) (min r b - max l a)
    rcases le_total r b with rb | rb <;> rcases le_total l a with la | la
    · right
      rw [min_eq_left rb,max_eq_right la] at v ⊢
      linarith only [v,le_abs_self (a+b-(l+r))]
    · left
      rw [min_eq_left rb,max_eq_left la] at v ⊢
      linarith only [v,le_abs_self (b-a-(r-l))]
    · left
      rw [min_eq_right rb,max_eq_right la] at v ⊢
      linarith only [v,neg_le_abs (b-a-(r-l))]
    · right
      rw [min_eq_right rb,max_eq_left la] at v ⊢
      linarith only [v,neg_le_abs (a+b-(l+r))]

theorem combine (h k d : ℝ) :
    lower h k d + lower k h (-d) = (h+k)*(d^2+(k-h)^2)/4 := by
  unfold lower
  ring

theorem cap {h k d m : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (side : m ≤ |k-h| ∨ m ≤ |d|) :
    (h+k)*m^2/4 ≤ (h+k)*(d^2+(k-h)^2)/4 := by
  have a : m^2 ≤ d^2+(k-h)^2 := by
    rcases side with e|e
    · linarith only [pow_le_pow_left₀ hm e 2, sq_abs (k-h), sq_nonneg d]
    · linarith only [pow_le_pow_left₀ hm e 2, sq_abs d, sq_nonneg (k-h)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a (add_nonneg hh hk))
    (by norm_num)

theorem sharpCap {u h k d m : ℝ} (hu : u^3 = 2)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hm : 0 ≤ m) (sum : m ≤ h+k)
    (side : m ≤ |k-h| ∨ m ≤ |d|) :
    (u-1)/2*h*m^2 ≤ lower h k d := by
  unfold lower
  rcases side with e|e
  · have w : m^2 ≤ (k-h)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hm e 2
    linarith only [mul_le_mul_of_nonneg_right (SpanCharge.cubeCap hu).2
      (mul_nonneg hh (sq_nonneg m)),mul_le_mul_of_nonneg_left w hh,
      mul_nonneg hk (sq_nonneg d),mul_nonneg (sq_nonneg (k-h)) hk]
  · have w : m^2 ≤ d^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hm e 2
    rcases le_total ((u-1)/2*h) (k/4) with z|z
    · linarith only [mul_le_mul_of_nonneg_right z (sq_nonneg m),
        mul_le_mul_of_nonneg_left w hk,mul_nonneg (sq_nonneg (k-h))
          (add_nonneg hk (show 0 ≤ 2*h by positivity))]
    have e1 := SpanCharge.mixed hu hh hk (le_refl h)
    unfold SpanCharge.inner SpanCharge.outer at e1
    linarith only [e1,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm sum 2)
      (sub_nonneg.mpr z),mul_le_mul_of_nonneg_left w hk]

#print axioms movement
#print axioms combine
#print axioms cap
#print axioms sharpCap
end
end Periodic.CenterForm
