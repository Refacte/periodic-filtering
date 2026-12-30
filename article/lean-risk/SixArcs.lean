import MonoRoot

namespace Periodic.SixArcs
noncomputable section
open Set
set_option maxHeartbeats 1900000

def h (x : ℝ) := 2*x-x^2

variable {t e u f r g : ℝ}

theorem ordered (ha : t ≤ u) (hb : u ≤ 1) : h t ≤ h u := by
  unfold h
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 2-u-t by linarith)]

/-- If the second following height is negative, the new terminal arc
must instead force a high knot. -/
theorem crossing (hu : u ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1)
    (hl : 0.265 ≤ e) (ha : h e+h u ≤ 1) (hb : 1 ≤ u^2+g^2) :
    1/2 < g^2 := by
  have bound : u < 0.7 := by
    by_contra! h'
    have v := ordered hl he.2
    have w := ordered h' hu.2
    unfold h at *
    linarith only [ha,v,w]
  linarith only [hb,pow_le_pow_left₀ hu.1 bound.le 2]

theorem square {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hu : u ≤ 1) (ha : l*(1-t) ≤ u)
    (hb : t^2+h e+h u+f^2 ≤ 1) :
    (1+l)*(h e+f^2) ≤ 1-l := by
  have b := pow_le_pow_left₀ (sub_nonneg.mpr hu) (sub_le_sub_left ha 1) 2
  have c : h e+f^2 ≤ (1-l*(1-t))^2-t^2 := by
    unfold h at *
    linarith only [hb,b]
  have q := mul_nonneg (sub_nonneg.mpr hl') (sq_nonneg ((1+l)*t-l))
  linarith only [mul_le_mul_of_nonneg_left c (show 0 ≤ 1+l by linarith),q]

/-- Scalar consequence of two consecutive curvature and stationarity comparisons. -/
theorem junction (ht : t ≤ 1) (he : e ≤ 1) (hu : u ∈ Icc (0:ℝ) 1) (hf : 0 ≤ f)
    (ha : e*(1-t) ≤ u*(1-f)) (hb : t^2+h e+h u+f^2 ≤ 1) :
    e < 0.312 ∧ (0.265 ≤ e → f < 0.204 ∧ u < 0.322) := by
  constructor
  · by_contra! w
    have p := ordered w he
    have v := square (by norm_num : (0:ℝ) ≤ 0.312) (by norm_num) hu.2
      (show 0.312*(1-t) ≤ u by
        linarith only [mul_le_mul_of_nonneg_right w (sub_nonneg.mpr ht),ha,mul_nonneg hu.1 hf]) hb
    unfold h at *
    linarith only [p,v,sq_nonneg f]
  intro w
  have p := ordered w he
  constructor
  · by_contra! z
    have v := square (by norm_num : (0:ℝ) ≤ 0.265/0.796) (by norm_num) hu.2
      (show (0.265/0.796)*(1-t) ≤ u by
        linarith only [mul_le_mul_of_nonneg_right w (sub_nonneg.mpr ht),ha,
          mul_le_mul_of_nonneg_left z hu.1]) hb
    unfold h at *
    linarith only [p,v,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.204) z 2]
  · by_contra! z
    have v := ordered z hu.2
    unfold h at *
    linarith only [p,v,hb,sq_nonneg t,sq_nonneg f]

/-- Scalar contradiction at the next cell, under a one-percent persistence hypothesis. -/
theorem step (hu : u ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r)
    (hg : g ∈ Icc (0:ℝ) 0.312)
    (h1 : (1-r)^2 ≤ u^2+h f+0.0017+g^2)
    (h2 : 0.99*r*(1-g) ≤ f*(1-u))
    (fx : f < 0.204) (ux : u < 0.322) : False := by
  have p : 0.7+0.3*u ≤ 1-r := by
    linarith only [h2,mul_le_mul_of_nonneg_left hg.2 hr,
      mul_le_mul_of_nonneg_right fx.le (sub_nonneg.mpr hu.2),hu.2]
  have b := pow_le_pow_left₀ (by linarith [hu.1] : 0 ≤ 0.7+0.3*u) p 2
  have c := mul_nonneg hu.1 (by linarith : 0 ≤ 0.42-0.91*u)
  have d := ordered fx.le (by norm_num)
  unfold h at *
  linarith only [h1,b,c,d,pow_le_pow_left₀ hg.1 hg.2 2]

theorem terminal (ht : t ≤ 1) (he : e ≤ 1) (hu : u ∈ Icc (0:ℝ) 1) (hf : 0 ≤ f)
    (ha : e*(1-t) ≤ u*(1-f)) (hb : t^2+h e+h u+f^2 ≤ 1)
    (hr : 0 ≤ r) (hg : g ∈ Icc (0:ℝ) 0.312)
    (h1 : (1-r)^2 ≤ u^2+h f+0.0017+g^2)
    (h2 : 0.99*r*(1-g) ≤ f*(1-u)) :
    e < 0.265 := by
  by_contra! w
  obtain ⟨fx,ux⟩ := (junction ht he hu hf ha hb).2 w
  exact step hu hr hg h1 h2 fx ux

#print axioms ordered
#print axioms crossing
#print axioms square
#print axioms junction
#print axioms step
#print axioms terminal
end
end Periodic.SixArcs
