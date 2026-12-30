import ProfileMatch
import ArcReference

namespace Periodic.ArcProfile
noncomputable section
open Set ProfileLaw ProfileUnique
set_option maxHeartbeats 2800000

variable {u : ℝ} {x : ℕ → ℝ}

theorem enclosure (h : Solution u x) :
    u ∈ Ioo (0.0261537:ℝ) 0.0261538 ∧ root u ∈ Ioo (0.2301987:ℝ) 0.2301988 := by
  obtain ⟨hl,hu⟩ := ProfileExact.enclosure h
  have h₁ : 0.0261537159 ≤ u := by
    by_contra! k
    linarith only [hl,pow_le_pow_left₀ h.range.1.le k.le 2]
  have h₂ : u ≤ 0.0261537160 := by
    by_contra! k
    linarith only [hu,pow_le_pow_left₀ (by norm_num) k.le 2]
  have hp : (root u)^2 = 2*u+u^2 := Real.sq_sqrt (by linarith only [hl,h₁])
  have hb : 0 ≤ root u := Real.sqrt_nonneg _
  refine ⟨⟨by linarith only [h₁],by linarith only [h₂]⟩,?_,?_⟩
  · by_contra! k
    linarith only [hp,h₁,hl,pow_le_pow_left₀ hb k 2]
  · by_contra! k
    linarith only [hp,h₂,hu,pow_le_pow_left₀ (by norm_num) k 2]

theorem profile (h : Solution u x) : ArcReference.Profile u (root u) (T x) (E x) := by
  have b := ProfileBound.arcs h 0
  simp only [if_true,mem_Ioo] at b
  exact ⟨by linarith only [(enclosure h).1.1],Real.sqrt_nonneg _,
    Real.sq_sqrt (by linarith only [h.range.1,sq_nonneg u]),ProfileMatch.reference h,
    ⟨b.1.1.le,b.1.2.le⟩,⟨b.2.1.le,b.2.2.le⟩,(initial h).1,(initial h).2⟩

theorem estimates (h : Solution u x) :
    T x 0*(1-E x 0) ≤ 0.237 ∧ 0.40808 ≤ (1-T x 0)^2-(E x 0)^2 ∧
    (1-T x 0)^2-(E x 0)^2 ≤ 0.40833 := by
  obtain ⟨r,s⟩ := enclosure h
  have l := (profile h).eq
  have v := (initial h).2
  refine ⟨?_,?_,?_⟩
  · rw [(initial h).1]
    linarith only [mul_le_mul (show 1+u ≤ 1+0.0261538 by linarith only [r.2]) s.2.le
      (show 0 ≤ root u by linarith only [s.1]) (by norm_num)]
  · linarith only [l,v,r.2,s.1]
  · linarith only [l,v,r.1,s.2]

#print axioms enclosure
#print axioms profile
#print axioms estimates
end
end Periodic.ArcProfile
