import CenterFloor
import CenterIntegral

namespace Periodic.CenterBound
noncomputable section
open Set MeasureTheory CenterForm CenterFloor CenterIntegral
open scoped symmDiff
set_option maxHeartbeats 2400000
variable {Y D W X F V : ℝ → ℝ} {P l r a b u : ℝ}

/-- The directed estimate keeps both displacement and width information. -/
theorem directed (c : Local.Cell Y D W) (hp : 0 ≤ P)
    (p : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t) (s : Support Y l r)
    (h : 0 ≤ a) (e : a ≤ b) (k : b ≤ 1) :
    P*lower (r-l) (b-a) (a+b-(l+r)) ≤ 2 * ∫ t in Icc l r ∆ Icc a b, |Y t| := by
  obtain ⟨i,j,o⟩ := order s
  exact center c.cont i j o h e k (comparison c hp p s)

theorem single (c : Local.Cell Y D W) (hp : 0 ≤ P)
    (p : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t) (s : Support Y l r)
    (h : 0 ≤ a) (e : a ≤ b) (k : b ≤ 1) (hu : u^3 = 2) :
    (u-1)/2*P*(r-l)*(volume.real (Icc l r ∆ Icc a b))^2 ≤
      2 * ∫ t in Icc l r ∆ Icc a b, |Y t| := by
  have j := (order s).2.1
  obtain ⟨pos,w,side⟩ := movement j e
  have t := sharpCap hu (sub_nonneg.mpr j) (sub_nonneg.mpr e) pos w side
  rw [width j e]
  linarith only [mul_le_mul_of_nonneg_left t hp,directed c hp p s h e k]

theorem pair (c : Local.Cell Y D W) (d : Local.Cell X F V) (hp : 0 ≤ P)
    (p : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t) (q : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ V t)
    (s : Support Y l r) (h : Support X a b) :
    P*((r-l)+(b-a))*((a+b-(l+r))^2+((b-a)-(r-l))^2)/4 ≤
      2 * ∫ t in Icc l r ∆ Icc a b, |Y t|+|X t| := by
  obtain ⟨i,j,o⟩ := order s
  obtain ⟨e,f,g⟩ := order h
  have sub := covers i o e g
  rw [integral_add (c.cont.abs.integrableOn_Icc.mono_set sub)
    (d.cont.abs.integrableOn_Icc.mono_set sub)]
  have z := directed d hp q h i j o
  rw [symmDiff_comm,show l+r-(a+b) = -(a+b-(l+r)) by ring] at z
  have w := add_le_add (directed c hp p s e f g) z
  rw [← mul_add, combine] at w
  linarith only [w]

theorem both (c : Local.Cell Y D W) (d : Local.Cell X F V) (hp : 0 ≤ P)
    (p : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t) (q : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ V t)
    (s : Support Y l r) (h : Support X a b) :
    P*((r-l)+(b-a))*(volume.real (Icc l r ∆ Icc a b))^2/4 ≤
      2 * ∫ t in Icc l r ∆ Icc a b, |Y t|+|X t| := by
  have j := (order s).2.1
  have f := (order h).2.1
  obtain ⟨pos,_,side⟩ := movement j f
  have t := cap (sub_nonneg.mpr j) (sub_nonneg.mpr f) pos side
  rw [width j f]
  linarith only [mul_le_mul_of_nonneg_left t hp,pair c d hp p q s h]

#print axioms directed
#print axioms single
#print axioms pair
#print axioms both
end
end Periodic.CenterBound
