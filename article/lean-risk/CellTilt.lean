import PoleGram
namespace Periodic.CellTilt
noncomputable section
set_option maxHeartbeats 2400000

/-- Weight of [u,v] against the left hat. -/
def area (u v : ℝ) : ℝ := (v-u)*(1-(v+u)/2)

/-- Tilted-root bounds after division-free comparison of the linear factors. -/
theorem nearRoot {Q x w b l c : ℝ} (h : l < b) (hw : 0 < w)
    (gain : 2*w*(1-9/4*l) ≤ Q*x*(b-l))
    (fit : c*(b-l) ≤ 1-9/4*l) : 2*w*c ≤ Q*x := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left fit (by positivity : 0 ≤ 2*w)).trans gain

theorem farRoot {Q x w a r c : ℝ} (h : a < r) (hw : 0 < w)
    (loss : 0.98*Q*x*(r-a) ≤ 2*w*(9/4*r-1))
    (fit : 9/4*r-1 ≤ c*(r-a)) : 0.98*Q*x ≤ 2*w*c := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
  rw [mul_assoc (2*w)]
  exact loss.trans (mul_le_mul_of_nonneg_left fit (by positivity))

/-- Subtracting w(1-9t/4). The case with a missing left arc is included. -/
theorem minus {Q w a b l r : ℝ} (hQ : 0 < Q) (hw : 0 < w)
    (a0 : 0.24 ≤ a) (a1 : a ≤ 0.26) (b0 : 0.74 ≤ b) (b1 : b ≤ 0.76)
    (la : l ≤ a) (sr : 4/9 ≤ r) (rb : r ≤ b)
    (left : l = 0 ∨ 2*w*(1-9/4*l) ≤ Q*(a-l)*(b-l))
    (right : 0.98*Q*(b-r)*(r-a) ≤ 2*w*(9/4*r-1)) :
    area r b < area l a := by
  unfold area
  rcases left with hl|hl
  · subst l
    have u := mul_nonneg (sub_nonneg.mpr a0) (show 0 ≤ 1-(a+0.24)/2 by linarith)
    have v := sq_nonneg (1-b)
    have z := mul_nonneg (show 0 ≤ r-4/9 by linarith) (show 0 ≤ 2-4/9-r by linarith)
    nlinarith only [u,v,z]
  have x := nearRoot (by linarith : l < b) hw hl (c := 0.83) (by linarith)
  have y := farRoot (by linarith : a < r) hw right (c := 1.42) (by linarith)
  have h : (1-(4/9+0.74)/2)*(b-r) < 0.74*(a-l) := by
    apply lt_of_mul_lt_mul_left _ hQ.le
    linarith only [x,y,hw]
  have u := mul_nonneg (sub_nonneg.mpr la) (show 0 ≤ 1-(a+l)/2-0.74 by linarith)
  have v := mul_nonneg (sub_nonneg.mpr rb) (show 0 ≤ (b+r)/2-(4/9+0.74)/2 by linarith)
  linarith only [u,v,h]

/-- Adding w(1-9t/4). A clamped right endpoint may satisfy a strict inequality. -/
theorem plus {Q w a b l r : ℝ} (hQ : 0 < Q) (hw : 0 < w)
    (a1 : a ≤ 0.26) (b0 : 0.74 ≤ b) (b1 : b ≤ 0.76)
    (al : a ≤ l) (ls : l ≤ 4/9) (br : b ≤ r) (r1 : r ≤ 1)
    (left : 2*w*(1-9/4*l) ≤ Q*(l-a)*(b-l))
    (right : 0.98*Q*(r-b)*(r-a) ≤ 2*w*(9/4*r-1)) :
    area b r < area a l := by
  unfold area
  by_contra! bad
  have d : l-a < 0.053 := by
    have u := mul_nonneg (sub_nonneg.mpr al) (show 0 ≤ (4/9+0.26)/2-(a+l)/2 by linarith)
    have v := mul_nonneg (sub_nonneg.mpr b0) (show 0 ≤ 2-0.74-b by linarith)
    linarith only [bad,u,v,sq_nonneg (1-r)]
  have x := nearRoot (by linarith : l < b) hw left (c := 0.66) (by linarith)
  have y := farRoot (by linarith : a < r) hw right (c := 1.69) (by linarith)
  have h : 0.26*(r-b) < (0.74-0.053/2)*(l-a) := by
    apply lt_of_mul_lt_mul_left _ hQ.le
    linarith only [x,y,hw]
  have u := mul_nonneg (sub_nonneg.mpr al)
    (show 0 ≤ 1-(a+l)/2-(0.74-0.053/2) by linarith)
  have v := mul_nonneg (sub_nonneg.mpr br) (show 0 ≤ (b+r)/2-0.74 by linarith)
  linarith only [u,v,h,bad]

/-- Input from the two quadratic chord comparisons. A x y is the left
    sign moment with endpoint increments x,y relative to the tested arc.
    The root conditions include the factor two from the sign jump. -/
structure Data (A : ℝ → ℝ → ℝ) (Q a b : ℝ) : Prop where
  pos : 0 < Q
  a0 : 0.24 ≤ a
  a1 : a ≤ 0.26
  b0 : 0.74 ≤ b
  b1 : b ≤ 0.76
  mono : ∀ x, Monotone (A x)
  sub : ∀ w : ℝ, 0 < w → ∃ l r, l ≤ a ∧ 4/9 ≤ r ∧ r ≤ b ∧
    (l = 0 ∨ 2*w*(1-9/4*l) ≤ Q*(a-l)*(b-l)) ∧
    0.98*Q*(b-r)*(r-a) ≤ 2*w*(9/4*r-1) ∧
    A (-w) (5/4*w) = A 0 0 + 2*(area r b - area l a)
  add : ∀ w : ℝ, 0 < w → ∃ l r, a ≤ l ∧ l ≤ 4/9 ∧ b ≤ r ∧ r ≤ 1 ∧
    2*w*(1-9/4*l) ≤ Q*(l-a)*(b-l) ∧
    0.98*Q*(r-b)*(r-a) ≤ 2*w*(9/4*r-1) ∧
    A w (-(5/4*w)) = A 0 0 + 2*(area a l - area b r)

variable {A : ℝ → ℝ → ℝ} {Q a b : ℝ} (h : Data A Q a b)
include h

theorem tiltMinus {w : ℝ} (hw : 0 < w) : A (-w) (5/4*w) < A 0 0 := by
  obtain ⟨l,r,la,sr,rb,left,right,val⟩ := h.sub w hw
  have t := minus h.pos hw h.a0 h.a1 h.b0 h.b1 la sr rb left right
  linarith only [val,t]

theorem tiltPlus {w : ℝ} (hw : 0 < w) : A 0 0 < A w (-(5/4*w)) := by
  obtain ⟨l,r,al,ls,br,r1,left,right,val⟩ := h.add w hw
  have t := plus h.pos hw h.a1 h.b0 h.b1 al ls br r1 left right
  linarith only [val,t]

/-- The barrier used in the propagation theorem, with signs retained. -/
theorem barrier {u v : ℝ} (bad : u*(A 0 0 - A (-u) (-v)) < 0) :
    u*v < 0 ∧ 5/4*|u| < |v| := by
  rcases lt_trichotomy u 0 with hu|hu|hu
  · have d : 5/4*(-u) < v := by
      by_contra! m
      have e := (tiltPlus h (neg_pos.mpr hu)).trans_le
        (h.mono (-u) (show -(5/4*(-u)) ≤ -v by linarith))
      exact bad.not_ge (mul_nonneg_of_nonpos_of_nonpos hu.le (sub_nonpos.mpr e.le))
    have hv : 0 < v := by linarith
    rw [abs_of_neg hu,abs_of_pos hv]
    exact ⟨mul_neg_of_neg_of_pos hu hv,d⟩
  · simp [hu] at bad
  · have d : 5/4*u < -v := by
      by_contra! m
      have e := (h.mono (-u) m).trans_lt (tiltMinus h hu)
      exact bad.not_ge (mul_nonneg hu.le (sub_nonneg.mpr e.le))
    have hv : v < 0 := by linarith
    rw [abs_of_pos hu,abs_of_neg hv]
    exact ⟨mul_neg_of_pos_of_neg hu hv,d⟩

#print axioms nearRoot
#print axioms farRoot
#print axioms minus
#print axioms plus
#print axioms tiltMinus
#print axioms tiltPlus
#print axioms barrier
end
end Periodic.CellTilt
