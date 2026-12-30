import GridMinimum
import GridWidth
import GridChord
namespace Periodic.GridSecant
noncomputable section
open Set
set_option maxHeartbeats 1200000
variable {f g h : ℝ → ℝ} {l d w u a c δ y R : ℝ}

theorem chord (hd : 0 ≤ d) (hd' : d ≤ w)
    (hf : ∀ t ∈ Icc l (l+w), HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc l (l+w), HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Icc l (l+w), |h t| ≤ 1/32)
    (hz : |f (l+d)-(l+d)| ≤ u/128) :
    |w*(f l-l)-d*((f l-l)-(f (l+w)-(l+w)))| ≤ w*(w^2/256+u/128) := by
  have h₀ : l ≤ l+w := by linarith
  have hr : l+d ∈ Icc l (l+w) := ⟨by linarith, by linarith⟩
  have ha := GridMinimum.tangent hf hg hh hr (left_mem_Icc.mpr h₀)
  have hc := GridMinimum.tangent hf hg hh hr (right_mem_Icc.mpr h₀)
  refine GridTangent.residual (s := g (l+d)) hd hd' hz ?_ ?_
  · convert ha using 2 <;> ring
  · convert hc using 2 <;> ring

/-- One secant step, measured from the left end of the current interval. -/
theorem update (hd : 0 ≤ d) (hd' : d ≤ w) (hu : 0 < u) (hw : 2*u < w)
    (h3 : w ≤ 3) (hδ : δ ≤ u/512)
    (hf : ∀ t ∈ Icc l (l+w), HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc l (l+w), HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Icc l (l+w), |h t| ≤ 1/32)
    (hz : |f (l+d)-(l+d)| ≤ u/128)
    (hl : |f (l+w)-f l| ≤ w/8)
    (ha : |a-(f l-l)| ≤ u/512) (hc : |c-(f (l+w)-(l+w))| ≤ u/512)
    (hy : |y-w*a/(a-c)| ≤ δ)
    (hr : u/16+w^2/128 ≤ R) (hr' : R ≤ u/16+w^2/128+δ) :
    3*w ≤ 4*(a-c) ∧ max 0 (y-R) ≤ d ∧ d ≤ min w (y+R) ∧
    min w (y+R)-max 0 (y-R) ≤ u/4+w^2/64 ∧
    min w (y+R)-max 0 (y-R) < w := by
  have hq := chord hd hd' hf hg hh hz
  obtain ⟨hs,hc'⟩ := GridChord.finite hu hw hδ hd hd'
    (GridTangent.lipschitz hl) ha hc hq hy
  obtain ⟨h₁,h₂,h₃⟩ := GridWidth.cut hc' hd hd' hr hr' hδ
  exact ⟨hs,h₁,h₂,h₃,GridWidth.shrinking hw (hd.trans hd') h3 h₃⟩

#print axioms chord
#print axioms update
end
end Periodic.GridSecant
