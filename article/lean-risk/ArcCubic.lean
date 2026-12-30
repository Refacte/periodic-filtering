import Local

namespace Periodic.ArcCubic
noncomputable section
open Set
set_option maxHeartbeats 1900000

variable {K D W : ℝ → ℝ} {r s a b : ℝ}

/-- Removing the cubic with the given roots leaves second derivative
W(t)-b*t. The constant part of an affine comparison is handled by Rolle. -/
def curve (b r s t : ℝ) := b*(t^3-(r^2+r*s+s^2)*t+r*s*(r+s))/6

def slope (b r s t : ℝ) := b*(3*t^2-(r^2+r*s+s^2))/6

theorem strip (h : Local.Cell K D W) (b r s : ℝ) :
    Local.Cell (fun t => K t-curve b r s t) (fun t => D t-slope b r s t)
      (fun t => W t-b*t) := by
  have u : Continuous (curve b r s) := by
    unfold curve
    exact (continuous_const.mul (((continuous_id'.pow 3).sub (continuous_const.mul continuous_id')).add
      continuous_const)).div_const _
  have v : Continuous (slope b r s) := by
    unfold slope
    exact (continuous_const.mul ((continuous_const.mul (continuous_id'.pow 2)).sub continuous_const)).div_const _
  refine ⟨h.cont.sub u,h.slope.sub v,?_,?_⟩
  · intro t ht
    have p := hasDerivAt_id' t
    have q := ((((p.pow 3).sub (p.const_mul (r^2+r*s+s^2))).add_const
      (r*s*(r+s))).const_mul b).div_const 6
    exact ((h.first t ht).sub q).congr_deriv (by unfold slope;ring)
  · intro t ht
    have p := hasDerivAt_id' t
    have q := ((((p.pow 2).const_mul 3).sub_const (r^2+r*s+s^2)).const_mul b).div_const 6
    exact ((h.second t ht).sub q).congr_deriv (by ring)

theorem interpolation (h : Local.Cell K D W) (b : ℝ)
    (hr : 0 ≤ r) (hs : s ≤ 1) (hrs : r < s) (kr : K r = 0) (ks : K s = 0)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ y ∈ Ioo (0:ℝ) 1, 6*K x = (3*(W y-b*y)+b*(x+r+s))*(x-r)*(x-s) := by
  have u : K r-curve b r s r = 0 := by rw [kr];unfold curve;ring
  have v : K s-curve b r s s = 0 := by rw [ks];unfold curve;ring
  obtain ⟨y,hy,he⟩ := Local.divided (strip h b r s) hr hs hrs u v x hx
  refine ⟨y,hy,?_⟩
  unfold curve at he
  linarith only [he]

theorem right (h : Local.Cell K D W) (hw : ∀ u ∈ Ioo (0:ℝ) 1, W u ≤ a+b*u)
    (hr : 0 ≤ r) (hs : s ≤ 1) (hrs : r < s) (kr : K r = 0) (ks : K s = 0) :
    6*K 1 ≤ (3*a+b*(1+r+s))*(1-r)*(1-s) := by
  obtain ⟨y,hy,he⟩ := interpolation h b hr hs hrs kr ks 1 ⟨zero_le_one,le_rfl⟩
  have hv := mul_le_mul_of_nonneg_right (hw y hy)
    (mul_nonneg (sub_nonneg.mpr (hrs.le.trans hs)) (sub_nonneg.mpr hs))
  linarith only [he,hv]

theorem left (h : Local.Cell K D W) (hw : ∀ u ∈ Ioo (0:ℝ) 1, a+b*u ≤ W u)
    (hr : 0 ≤ r) (hs : s ≤ 1) (hrs : r < s) (kr : K r = 0) (ks : K s = 0) :
    (3*a+b*(r+s))*r*s ≤ 6*K 0 := by
  obtain ⟨y,hy,he⟩ := interpolation h b hr hs hrs kr ks 0 ⟨le_rfl,zero_le_one⟩
  have hv := mul_le_mul_of_nonneg_right (hw y hy)
    (mul_nonneg hr (hr.trans hrs.le))
  linarith only [he,hv]

#print axioms strip
#print axioms interpolation
#print axioms right
#print axioms left
end
end Periodic.ArcCubic
